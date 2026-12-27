"""Compile the reconstructed formalization in isolation and audit all public theorems."""
import argparse, hashlib, os, re, shutil, subprocess, tempfile
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--replay",action="store_true",help="Also run the separate leanchecker executable")
args=p.parse_args()
root=Path(__file__).resolve().parent
os.chdir(root)
src=root/"proofs/Paperfolding.lean"
names=re.findall(r"^theorem (\S+)",src.read_text(encoding="utf-8"),re.M)
version=subprocess.check_output(["lean","--version"],text=True).strip()
print(version,flush=True)
if "version 4.33.1" not in version:
    raise SystemExit("Expected Lean 4.33.1")
print("SHA-256",hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    shutil.copy(src,d)
    shutil.copy(root/"lean-toolchain",d)
    env=dict(os.environ,LEAN_PATH=str(d))
    def run(*cmd):
        print("$"," ".join(cmd),flush=True)
        t=subprocess.run(cmd,cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(t.stdout.replace(tmp,"."),end="",flush=True)
        t.check_returncode()
        return t.stdout
    run("lean","-DwarningAsError=true","-o","Paperfolding.olean","Paperfolding.lean")
    (d/"Audit.lean").write_text("import Paperfolding\n"+"".join(
        "#print axioms Paperfold."+x+"\n" for x in names),encoding="utf-8")
    report=run("lean","-DwarningAsError=true","Audit.lean")
    ax={i.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",report) for i in group.split(",")}
    if "sorryAx" in report or ax-{"propext","Classical.choice","Quot.sound"} or not names:
        raise SystemExit("Unexpected dependencies")
    print("Public theorem audits",len(names),flush=True)
    if args.replay:
        run("leanchecker","--fresh","-v","Paperfolding")
    print("All selected checks passed.")

