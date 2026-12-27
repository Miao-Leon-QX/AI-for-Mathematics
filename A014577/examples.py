"""Finite Hamming spectra for A014577. Qixin Miao. Python 3.10+, standard library."""
import argparse
from pathlib import Path
import json

def bit(i):
    t = i+1
    return int((t // (t & -t)) % 4 == 1)

def cover(n):
    return 6 * (1 << (n-1).bit_length())

def width(n):
    weight = sum(map(bit,range(n)))
    low = high = weight
    for i in range(cover(n)-1):
        weight += bit(i+n)-bit(i)
        low,high = min(low,weight),max(high,weight)
    return high-low

def factors(n):
    mask = (1 << n)-1
    val = 0
    for i in range(n-1):
        val = (val << 1) | bit(i)
    for x in range(cover(n)):
        val = ((val << 1) | bit(x+n-1)) & mask
        yield val

def check(k,m):
    if not (k >= 3 and m >= 1):
        raise ValueError("Expected k >= 3 and m >= 1")
    n = (1 << (k+2))*m
    w = width(2*m)
    blocks = list(factors(n))
    found = [set() for _ in range(k+1)]
    found[k].add(0)
    layers = [0]+[min(k,(z & -z).bit_length()-1) for z in range(1,len(blocks))]
    for i,x in enumerate(blocks):
        for j in range(i):
            found[layers[i-j]].add((x^blocks[j]).bit_count())
    centers = [n//2]+[12*m*(1 << (k-r-1)) for r in range(1,k)]
    bands = []
    for r,c in enumerate(centers):
        if found[r] != set(range(c-w,c+w+1)):
            raise AssertionError((k,m,r))
        bands.append([c-w,c+w])
    cross_min = min(map(min,found[:-1]))
    assert cross_min == 12*m-w and max(found[-1]) <= 8*m
    collisions = [(r,t,d) for r in range(k+1) for t in range(r+1,k+1)
                  for d in sorted(found[r]&found[t])]
    assert collisions == ([(0,2,14)] if (k,m)==(3,1) else [])
    return dict(k=k,m=m,length=n,width=w,bands=bands,min_cross_phase=cross_min,
                max_errors=(cross_min-1)//2,collisions=collisions,
                distinct_start_pairs=len(blocks)*(len(blocks)-1)//2)

def example():
    rows = {i:"".join(str(bit(i+j)) for j in range(32)) for i in (3,4,12,80)}
    def dist(x,y):
        return sum(u!=v for u,v in zip(x,y))
    assert [dist(rows[i],rows[80]) for i in (3,4,12)] == [14,14,10]
    z = list(rows[12])
    for i in [j for j in range(32) if z[j]!=rows[80][j]][:5]:
        z[i] = rows[80][i]
    assert dist(z,rows[12]) == dist(z,rows[80]) == 5
    return dict(words=rows,ambiguous_observation="".join(z))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case",type=int,nargs=2,metavar=("K","M"))
    parser.add_argument("--bfile",type=Path,help="Optional local OEIS b014577.txt for a prefix comparison")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O")
    if args.bfile:
        count = 0
        for line in args.bfile.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                i,b = map(int,line.split())
                assert i == count and bit(i)==b
                count += 1
        assert count > 0
        print("Matching OEIS terms",count)
    cases = [args.case] if args.case else [(3,m) for m in range(1,7)]+[(4,1),(4,2),(4,3),(5,1),(5,2),(6,1)]
    result = [check(k,m) for k,m in cases]
    print(json.dumps(dict(cases=result,total_pairs=sum(c["distinct_start_pairs"] for c in result),
                          example=example()),indent=2))

