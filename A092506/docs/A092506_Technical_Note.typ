#let title = "Fixed Gaps in the Adjacent Totient Equation of OEIS A092506"
#set document(title: title, author: "Qixin Miao", keywords: ("OEIS A092506", "Euler's totient", "Lean 4"), date: none)
#let ink = rgb("#182f44")
#let teal = rgb("#006d68")
#let slate = rgb("#425868")
#let hair = rgb("#bdcfce")
#let mist = rgb("#eef6f5")
#let sans = ("Lato","Libertinus Serif")
#let mono = ("DejaVu Sans Mono")
#let tag(body) = text(font:sans,weight:"bold",size:8.4pt,tracking:0.8pt,fill:teal,body)
#let sub(body) = block(above: 18pt, below: 10pt)[#text(size:15.2pt,weight:"bold",fill:ink,body)]
#let head(n,body) = block(above:0pt,below:13pt)[
  #tag[SECTION #n] #v(5pt)
  #text(size:23pt,weight:"bold",fill:ink,body)
]
#let linkto(url,body) = link(url,text(fill:teal,body))
#let focus(body) = block(width:100%,breakable:false,above:10pt,below:10pt,fill:mist,stroke:(left:2pt+teal),inset:(x:14pt,y:14pt),body)
#set page(paper:"a4",margin:(x:22mm, top:24mm, bottom:23mm),
 header: [
   #tag[AI FOR MATH] #h(8pt) #text(font:sans,size:8.5pt,fill:slate)[Formal number theory] #h(1fr) #tag[OEIS A092506]
   #v(4pt)#line(length:100%,stroke:0.6pt+hair)
 ],
 footer: context [
   #line(length:100%,stroke:0.6pt+hair)
   #v(4pt)
   #text(font:sans,size:8.5pt,fill:slate)[Qixin Miao    ·    Technical note    ·    Version 1.0.0] #h(1fr)
   #text(font:sans,size:8.5pt,fill:teal,weight:"bold")[#counter(page).display("1") / #counter(page).final().first()]
 ])
#set text(font:"Libertinus Serif",size:12.5pt,fill:ink,lang:"en")
#set par(leading:0.73em,spacing:1.04em,justify:true)
#show math.equation.where(block:true): set block(above:13pt,below:13pt)
#show raw: set text(font:mono,size:9.1pt,fill:teal)
#let phi = $phi.alt$
#let byline = [#text(font:sans,size:11pt,weight:"bold")[Qixin Miao] #h(8pt) #text(font:sans,size:9pt)[#linkto("https://orcid.org/0009-0003-8664-632X")[ORCID 0009-0003-8664-632X]]]
#block(above:0pt,below:11pt)[
  #set par(leading:0.35em,justify:false)
  #text(size:26.5pt,weight:"bold")[Fixed Gaps in the Adjacent Totient \ Equation of OEIS A092506]
]
#byline
#v(12pt)
#tag[ABSTRACT]
#v(1pt)
We study the difference between the two sides of a totient equation proposed by Benoit Cloitre. A bound on composite integers in terms of the cototient gives a classification above a quadratic threshold. We recover the equality case, classify all solutions at gap one and determine two exact solution sets at larger gaps. The proofs, including the finite cases, are formalized in Lean 4.
#sub[1. The adjacent equation]
For an integer $x >= 2$, let $phi$ denote Euler’s totient and define
$ D(x) = floor((3x-2)/2) - phi(x) - phi(x-1). $
Cloitre’s conjecture for OEIS A092506 asks whether $D(x)=0$ holds precisely for primes of the form $2^j + 1$, with $j >= 0$ [1]. We retain the size of the difference and study $D(x)=d$ for a prescribed nonnegative integer $d$.
#focus[
  *Fixed-gap bound.* Suppose $d>1$ and neither $d$ nor $d-1$ is a power of two. Every solution of $D(x)=d$ satisfies
  $ x <= 2d^2 + 1. $
  For $d=6$ this reduces the search to $x<=73$. The only solutions are *26 and 37*.
]
#sub[The cototient of a composite integer]
For $n>=1$ put $C(n)=n-phi(n)$. By Gauss’s divisor-sum identity,
$ C(n) = sum_(a divides n, a < n) phi(a). $
If $b$ is a positive proper divisor of $n$, then every divisor of $b$ is also a proper divisor of $n$. Hence $b=sum_(a divides b) phi(a) <= C(n)$. For a composite integer $n=a b$ with $a,b>1$, apply this inequality to both factors to obtain
$ n <= C(n)^2. $
This estimate rules out large composite arguments when the gap is small. The other two possibilities satisfy $C(1)=0$ and $C(p)=1$ for every prime $p$.
#pagebreak()

#head("02")[Classification above the threshold]
Write $r = 2^k m > 0$ with $m$ odd and $k>=0$. Since $2^(k+1)$ and $m$ are coprime, multiplicativity gives $phi(2r)=2^k phi(m)$. For any positive integer $y$ we therefore have
$ phi(2r) + phi(y) + C(y) + 2^k C(m) = r + y. $
#focus[
  *Two-argument theorem.* Fix integers $g>=0$, $r>g^2$ and $y>(g+1)^2$. Then
  $ phi(2r) + phi(y) + g + 1 = r + y $
  holds if and only if $y$ is prime and one of the following conditions holds.
  #set list(spacing:5pt)
  - $g=0$ and $r$ is a power of two, including $1$.
  - $g$ is a power of two and $r=g p$ for an odd prime $p$.
]
*Proof.* The identity above yields $C(y)+2^k C(m)=g+1$. If $y$ were composite, we would have $y <= C(y)^2 <= (g+1)^2$, contrary to the hypothesis. Thus $y$ is prime and $g=2^k C(m)$. A composite $m$ would imply
$ r = 2^k m <= 2^k C(m)^2 <= (2^k C(m))^2 = g^2, $
again a contradiction. Hence $m=1$ or $m$ is an odd prime. These alternatives give the two cases of the theorem. Conversely, in either case $C(y)=1$ and $2^k C(m)=g$. Substitution proves the equation.
#sub[Consecutive arguments]
For $x=2r+1$ or $x=2r$ with $r>=1$, substitution yields the exact identities
$ D(2r+1) &= C(2r+1) - 1 + 2^k C(m), \
  D(2r) &= C(2r-1) + 2^k C(m). $
Assume $D(x)=d>1$ and $x>2d^2+1$. Then $r>d^2$ in either case. For odd $x$ take $y=2r+1$ and $g=d$. The strict inequality $y>(d+1)^2$ follows from
$ 2d^2 + 3 - (d+1)^2 = (d-1)^2 + 1 > 0. $
For even $x$ take $y=2r-1$ and $g=d-1$. Then $y>d^2=(g+1)^2$. The theorem forces $d$ to be a power of two for odd $x$, or $d-1$ to be a power of two for even $x$. This proves the bound on page 1 by contraposition.

The exceptional cases are essential. The bound does not imply finiteness when $d$ or $d-1$ is a power of two.
#pagebreak()
#head("03")[Exact solutions at four gaps]
#sub[Gap zero]
For odd $x=2r+1$, the theorem with $g=0$ shows that equality holds precisely when $x$ is prime and $r$ is a power of two. For even $x=2r>=4$, the odd integer $2r-1$ is greater than one, so $C(2r-1)>=1$ and $D(2r)>=1$. Direct evaluation gives $D(2)=0$. Thus $D(x)=0$ holds precisely for primes $x=2^j+1$, including $2$. This characterizes the solutions without assuming that all Fermat primes are known.
#sub[Gap one]
For odd $x>=5$ apply the theorem with $g=1$. For even $x>=4$ apply it with $g=0$. The small inputs $2$ and $3$ both have gap zero. The resulting two families give the complete list of solutions of $D(x)=1$.
#block(above:4pt,below:6pt)[
  #set list(spacing:6pt)
  - $x=2p+1$ where $p$ is an odd prime and $x$ is also prime.
  - $x=2^j$ where $x-1$ is prime.
]
The consecutive solutions $7$ and $8$ illustrate the two families. Requiring $p$ to be odd excludes $x=5$, which has gap zero.
#sub[Gap three on the odd integers]
For $x=2r+1$ and $r>9$, the theorem would force $3$ to be a power of two. The nine cases $r=1,dots,9$ leave only $r=9$, so *19 is the unique odd solution*. Here $D(19)=27-18-6=3$. This example attains $r=d^2$, which explains the strict threshold in the odd classification. The parity restriction matters because $D(12)=17-4-10=3$ as well.
#sub[All solutions at gap six]
Neither $6$ nor $5$ is a power of two. The bound on page 1 rules out every $x>73$. Lean checks all remaining positive inputs and obtains the following values.
#v(4pt)
#table(
  columns:(0.7fr,1fr,1.1fr,1.6fr,1.4fr),align:center+horizon,stroke:none,
  fill:(c,r)=>if r==0 {mist},inset:(x:4pt,y:6pt),
  table.hline(stroke:0.7pt+teal),
  [$x$],[$phi(x)$],[$phi(x-1)$],[$floor((3x-2)/2)$],[$D(x)$],
  [*26*],[12],[20],[38],[$38-12-20=6$],
  [*37*],[36],[12],[54],[$54-36-12=6$],
  table.hline(stroke:0.5pt+hair)
)
#focus[
  *Conclusion.* The complete solution set is $\{26,37\}$. The quadratic bound proves that the finite check is exhaustive.
]
#pagebreak()

#head("04")[Proof verification and provenance]
#sub[Relation to the original result]
Genbox’s proof of the equality case uses strong induction to establish a bound on the totient of an even integer [2]. Kudriashov obtains the equality conditions by counting odd residues [3]. The present argument bounds composite integers by a divisor sum and retains both terms in the gap identities. This yields the two-argument theorem without requiring adjacency and the fixed-gap results of Section 3.
#sub[Lean 4.33.1]
The source attached to the public comment [4] was downloaded and compared byte for byte with the archived proof. The project checker accepted `OMA.solution` locally for `OMA.S_oeis_a092506.main` [5]. The project uses positive natural numbers. The additional endpoint $x=1$ fails its equality since $phi(0)=0$ in Lean and $phi(1)=1$.

For a nonnegative integer $d$, the formal predicate adds $d$ to the totient sum to avoid truncated subtraction. A separate Lean audit proves equivalence to the signed equation $D(x)=d$ for $x>=1$, using the same formula for $D$ at $1$. It also verifies both parity identities and the stated corollaries.
#v(2pt)
#block[
  #set text(size:11.3pt)
  #table(columns:(1.15fr,1.55fr),align:left+horizon,stroke:none,inset:(x:6pt,y:5pt),
   fill:(c,r)=> if r==0 {mist},
   table.hline(stroke:0.6pt+teal),
   [*Result*],[*Selected declarations in A092506*],
   [Composite bound and classification],[`composite_le_cost_sq`, `pair_iff`],
   [Exact zero and unit gaps],[`gap_zero_iff`, `gap_one_iff`],
   [Uniform bound and finite cases],[`bounded_gap`, `odd_gap_three_iff`, `gap_six_iff`],
   table.hline(stroke:0.5pt+hair))
]
The 13 primary and 9 supplementary axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. An independent Python sieve checked all 999,999 inputs from 2 to 1,000,000 and found no discrepancies. The proof of completeness uses the formal bound and Lean’s finite reductions.
#sub[Sources and disclosure]
#block[
 #set text(size:11pt)
 #set par(leading:0.56em,spacing:0.74em,justify:false)
 \[1\] OEIS Foundation. #linkto("https://oeis.org/A092506")[A092506]. See the conjecture of Benoit Cloitre, 2 March 2018.

 \[2\] Genbox. #linkto("https://github.com/lefttosolve2/open-math-agents/pull/7834")[Lean proof of A092506]. Left to Solve, pull request 7834, 27 November 2026.

 \[3\] A. Kudriashov. #linkto("https://github.com/iwasborninbali/oeis-A092506/blob/main/proof.md")[Proof of Cloitre’s conjecture on the totient equation]. GitHub, 2026.

 \[4\] Q. Miao. #linkto("https://github.com/lefttosolve2/open-math-agents/pull/7834#issuecomment-7655245235")[Fixed gaps in Cloitre’s totient equation]. #linkto("https://github.com/user-attachments/files/36263687/A092506_Lean_Proof.txt")[Lean source], 12 Dec 2026 (UTC).

 \[5\] Left to Solve. #linkto("https://lefttosolve.com/p/oeis-a092506")[Problem record] and #linkto("https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/statements/oeis-a092506.lean")[pinned statement] contributed by niclorusso.
 #v(4pt)
 #text(fill:slate)[OpenAI Codex assisted with the derivation, formalization, computation and preparation of this note.]
]
