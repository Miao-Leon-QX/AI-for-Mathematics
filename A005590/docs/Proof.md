# First Occurrences and Dyadic Multiplicities of Adjacent Pairs in A005590

**Qixin Miao** · Mathematical argument · Version 1.0.0

## 1. Two questions about one recurrence

Let $a(0)=0$, $a(1)=1$, $a(2n)=a(n)$ and $a(2n+1)=a(n+1)-a(n)$. For $i,j\in\mathbb Z$, define

$$
V(n)=(a(n),a(n+1)),\qquad C_{i,j}(k)=\#\{0\le n<2^k:V(n)=(i,j)\}.
$$

We ask for the earliest representative of each pair and for enough information to recover its counts at every width. Width zero includes the single starting index zero. The measurement of a pair at the right boundary uses $a(2^k)$.

Put $U(n)=(x,y)=(a(n)-a(n+1),a(n))$. This is an invertible change of coordinates, with $V(n)=(y,y-x)$. Appending 0 or 1 to the binary expansion gives, respectively,

$$
L(x,y)=(x+y,y),\qquad R(x,y)=(-y,-x).
$$

The initial state is $(-1,0)$, fixed by $L$. The map $R$ is an involution. Both maps preserve $\gcd(|x|,|y|)$. The two boundary states $(-1,0),(0,1)$ and the two open quadrants $xy>0$ form a forward invariant set. This follows by substitution. In particular $x+y\ne0$ on this set.

## 2. Unique representatives and first occurrences

Call an index sparse if its binary expansion contains no adjacent ones. Leading zeros are allowed. Since $R^2=1$, erasing any consecutive pair of ones preserves the final state. Erasures terminate and strictly decrease the represented integer. To see uniqueness, consider sparse indices by their suffixes. Each is either $2i$ or $4j+1$, with $i$ or $j$ sparse. The corresponding images are $L(U(i))$ and $RL(U(j))$.

In the first image the first coordinate has absolute value at least that of the second. In the second image the opposite inequality holds. Equality in the first case requires the input $(0,1)$ and gives $(1,1)$. Equality in the second case gives $(-1,-1)$. Thus the two images are disjoint. Within either branch one cancels the injective suffix map and uses induction on the sum of the two indices, with zero as the common base. Every pair has exactly one sparse representative. It is the least index producing that pair.

For completeness, the earlier zero-set test follows from $a(2i)=a(i)$, $a(4i+3)=a(i)$ and $a(4i+1)=-(x+y)\ne0$ for $U(i)=(x,y)$. For $n=2i$ the test at $3n$ reduces to $i$. For $n=4i+1$ it reduces to $i$ as well, since $3n=4(3i)+3$. For $n=4i+3$ the test fails since $3n=4(3i+2)+1$. These are exactly the sparse-index recursions. Consequently

$$
a(3n)=0\quad\Longleftrightarrow\quad V(n)\notin\{V(s):0\le s<n\}.
$$

The sparse words of length $k+2$ end in 0 or 01. Their counts satisfy the Fibonacci recurrence with initial values 1 and 2. With $F_0=0,F_1=1$, the number of distinct signed ordered pairs below width $k$ is therefore $F_{k+2}$, where the starting indices range from 0 through $2^k-1$.

## 3. Series and the inverse Euclidean algorithm

Let $H_{x,y}(z)$ count the transformed state $(x,y)$ by width, so $P_{i,j}(z)=\sum_{k\ge0} C_{i,j}(k)z^k=H_{i-j,i}(z)$. Work in $\mathbb Z[[z]]$. Splitting a prefix of twice the size into even and odd starting indices gives

$$
H_{x,y}=\mathbf1_{\{(x,y)=(-1,0)\}}+z(H_{x-y,y}+H_{-y,-x}).
$$

Set $B=1-z-z^2$ and $D=1-z^2$. The boundary equations give $BH_{-1,0}=1$ and $H_{0,1}=zH_{-1,0}$. For $x,y$ of the same strict sign and $|x|>|y|$, a zero-bit predecessor of $(-y,-x)$ has coordinates $(x-y,-x)$ of opposite signs. Hence the reverse term contributes exactly $z^2 H_{x,y}$, giving

$$
D H_{x,y}=z H_{x-y,y}.
$$

For $|x|<|y|$, only the reversed predecessor is feasible, giving $H_{x,y}=zH_{-y,-x}$. At equality, primitivity forces $(1,1)$ or $(-1,-1)$. The latter is reached only by reversing the former. Thus $BD H_{1,1}=z^2$ and $BD H_{-1,-1}=z^3$.

The following constructive description treats both signs at once. For positive coprime magnitudes $u,v$, let $(d,p,q)$ mean that $BD^dH_{u,v}=z^p$ and $BD^dH_{-u,-v}=z^q$.

| Magnitudes | New parameters |
|---|---|
| $(1,1)$ | $(1,2,3)$ |
| $(u+v,v)$ from $(u,v)$ | $(d+1,p+1,q+1)$ |
| $(v,u+v)$ from $(u,v)$ | $(d+1,q+2,p+2)$ |

To invert the construction for a positive unequal pair, subtract the smaller from the larger and put the difference first. The sum decreases and the gcd is preserved. The construction reaches every coprime pair. In particular $|p-q|=1$, so reversing both signs delays one of the two profiles by one width.

For any requested $(i,j)$ transform to $(x,y)=(i-j,i)$. It occurs exactly when either $(x,y)$ is one of the two boundary states, or $xy>0$ and $\gcd(|x|,|y|)=1$. A boundary state has $(m,d)=(0,0)$ or $(1,0)$ in the order given above. An interior state uses $m=p$ or $m=q$ according to the sign. Every attainable pair has

$$
P_{i,j}(z)=\frac{z^m}{(1-z-z^2)(1-z^2)^d}.
$$

Both factors have constant term 1. Lean uses the equivalent identity after multiplication by the denominator. Its leading coefficient is 1, which also proves existence of a realizing index. The two parameters do not generally identify an individual pair.

## 4. Two observations determine the entire profile

The first coefficients of $B^{-1}$ are $1,1,2$, and $D^{-d}=1+dz^2+O(z^4)$ as formal series. Thus the first positive width is $m$ and the first three counts are $1,1,d+2$. In particular the first width and the count at $m+2$ determine the entire dyadic profile. The formal proof obtains the same conclusion by iterating the coefficient identity for multiplication by $D$.

This delay cannot be shortened uniformly. For each integer $t\ge0$ consider

$$
(1,-3-t),\qquad (2,1-2t).
$$

The transformed states are $(4+t,1)$ and $(1+2t,2)$. At $t=0$ their parameters $(m,d)$ are $(5,4)$ and $(5,2)$. Increasing $t$ applies $L$ once to both states. Their starts therefore remain identical at $m=5+t$ and their depths differ by two. They agree at every width through $m+1$ and differ by two at $m+2$. This demonstrates sharpness even after arbitrarily long initial agreement.

## 5. An identity across the diagonal

For $i,j>0$ the descent equations yield

$$
D P_{i,-j}=zH_{j,i},\qquad D P_{i+j,i}=z^2H_{-i,-j}.
$$

If $j<i$, then $H_{j,i}=zH_{-i,-j}$. If $j\ge i$, then $H_{-i,-j}=zH_{j,i}$, including equality because the other predecessor $(0,-j)$ is impossible. Cancelling $D$ proves

$$
P_{i+j,i}=\begin{cases}P_{i,-j}&j<i,\\z^2P_{i,-j}&j\ge i.\end{cases}
$$

The identity includes the case of two zero series. For coprime $i,j$ the pairs are attainable, so the delay describes an actual difference in their first widths.

## 6. Formal coverage

All names below are in the Lean namespace `SignedFibers`. Both source files use the same proofs of these statements.

| Mathematical claim | Main declarations |
|---|---|
| Sparse representatives and first visits | `canonical`, `sparse_inj`, `first_visit` |
| Number of distinct values of the ordered pair | `distinct_pairs` |
| Exact occurrence test | `support`, `occurs`, `adjacent_iff` |
| Actual counts and formal series | `adjacent`, `P_count`, `transfer` |
| Euclidean descent and two signs | `path`, `signed_law`, `classified`, `sign_delay` |
| Identification and optimal delay | `opening`, `recover`, `identify`, `reconstruction`, `sharpness` |
| Diagonal transition | `phase`, `same_counts`, `delayed_counts` |
| Original target | `triple` and the separate project declaration `OMA.solution` |

The Python implementation compresses successive Euclidean subtractions using quotients. Its numerical checks are independent finite comparisons. No claim is made that the Python interpreter or the script itself is formally verified. For earlier results and attribution see [Related work](Related_Work.md).
