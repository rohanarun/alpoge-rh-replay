# Local divisibility of a product of Gram determinant ratios

How much divisibility can a single twist contribute at a prime $p$?
The square in the Hecke product and the dimension in the comparison
identity multiply the gain. Two denominators can absorb it. This note
tracks both and gives a conditional test at one place. It then uses
ranks of moment matrices to select one twist at several places.

## Where the exponent comes from

Fix data $D$, an $m$-fold twist $\tau$, and a lift index $1\le j\le m$.
Write $t_j$ for `τ.powTwist j`, $Q$ for the common modulus norm of these
twists, and $d$ for the dimension of the target forms. The good forms
at each lift have dimension $d$.

Let $Z_j(\tau)$ be [the squared norm determinant of the lift](../src/New/Determinant/Chain/NormOfChain.lean)
(`liftDeterminant`). Let $\Delta_j(t)$ be the determinant of
`liftCompression (comparisonOp j) t` and write $H_j(t)$ for
`heckeValueProd j t`. Dividing the comparison identity at $t_j$ by
its value at the trivial twist cancels the constant independent of $t$.
Rearranging gives

$$
\frac{Z_j(1)}{Z_j(\tau)}
= \frac{\Delta_j(t_j)}{\Delta_j(1)}
  \left(\frac{H_j(t_j)}{H_j(1)}\right)^{-d}.
$$

This is the identity used in `heightLe_liftDeterminant_ratio`.
See `IsComparisonOperator.exists_normDet_sq_mul_det_eq` and the
nonvanishing argument in [LiftVolumeHeight](../src/New/OneLift/LiftVolumeHeight.lean).

For each of the three exchange pairs at $j$, let $z_{ji}$ be its upper
endpoint. Put $s_j=\sum_i z_{ji}^2$. Let $B_j$ be the product of the
critical-value ratios over these pairs and their lower points
$1,\ldots,z_{ji}$, with the signs from
[`heckeValueProd_eq_mul_prod_ratio_sq`](../src/New/OneLift/HeckeValues/TwistedValueHeights.lean).
That lemma gives $H_j(t_j)/H_j(1)=Q^{s_j}B_j^2$.

Set $C_\tau=\prod_j\Delta_j(t_j)$, $C_0=\prod_j\Delta_j(1)$,
$R=\prod_j B_j^{-1}$ and $E=d\sum_j s_j$. Multiplying over the lifts gives

$$
Y=\prod_j\frac{Z_j(1)}{Z_j(\tau)}
 = \frac{C_\tau}{C_0 Q^E}(R^2)^d.
$$

## Accounting for the denominators

There is a positive integer $n$ depending only on $D$ such that
$n/C_0$ is an algebraic integer. Indeed,
`IsComparisonOperator.norm_map_det_liftCompression_le` bounds every
automorphic image of each $\Delta_j(1)$. A transcendental complex
number has unbounded orbit under field automorphisms of $\mathbb C$,
since one can extend a map between transcendence bases. Thus the
nonzero product $C_0$ is algebraic. Clear the denominator of its inverse
once, before choosing the twist.

Let $\mathcal O$ be the algebraic integers in $\mathbb C$. Fix a maximal
ideal $J$ above a rational prime $p$ with $p\nmid Q$. Suppose that for
nonnegative integers $k,e$ both

$$
p^k C_\tau \quad\text{and}\quad R^2/p^e
$$

belong to $\mathcal O_J$. Write $n=p^v u$ with $p\nmid u$. If
$g=ed-k-v\ge 0$, then $Y/p^g$ belongs to $\mathcal O_J$, as seen from

$$
\frac{Y}{p^g}
= (p^k C_\tau)\,\frac{n}{C_0}\,
  \frac{1}{uQ^E}\left(\frac{R^2}{p^e}\right)^d.
$$

The middle denominator is a unit at $J$. For example, when $p\nmid n$,
$k=0$ and $e=1$, the gain is $d$ powers of $p$.

## What one place rules out

If $g\ge 1$, the same twist rules out $b/Y^2\in\mathcal O$ for **every**
squarefree positive integer $b$. Otherwise multiplying by $(Y/p)^2$
would put $b/p^2$ in $\mathcal O_J$. Since
$\mathcal O_J\cap\mathbb Q=\mathbb Z_{(p)}$, this forces $p^2\mid b$.
For the intersection equality, a reduced rational fraction with
denominator divisible by $p$ would have unit numerator and nonunit
denominator at $J$, so it cannot lie in the local ring.

The qualification on $g$ matters. For a scalar $y=\sqrt p$, the
multiplier $1/y$ has absolute value $p^{-1/2}$ at every conjugate and
clears $y$ exactly. Yet $y/M$ integral for a positive integer $M$
forces $M^2\mid p$, so $M=1$. This example illustrates the gap between
a height bound and divisibility by a rational integer.

The factorization alone gives no twist satisfying the two local
hypotheses with $ed>k+v$. Even a witness at one place leaves open
simultaneous control of the auxiliary ratios at all required places
and the total gain across primes.

## Selecting one twist at finitely many places

Fix a nonempty finite set of places $s=(p,J,e,k)$, each satisfying
$ed>k+v_p(n)$. Use the **same** list of $K$ candidate twists at every
place. Write $Q_i,C_i,R_i,Y_i$ for the quantities above for candidate
$i$. The following test allows the Hecke and compression calculations
to use different weights and different evaluation points.

Work first at one place. For each candidate choose algebraic integers
$a_i,h_i,w_i$ satisfying

$$
h_i=a_i p^e R_i^{-2}, \qquad w_i p^k C_i\in\mathcal O.
$$

These choices may vary with the place. In the residue field
$\mathcal O/J$, use weights $c_i=\overline{Q_i h_i}$ for the Hecke
test and $b_i=\overline{w_i}$ for the compression test. If both weights
are nonzero at index $i$, then $p\nmid Q_i$ and

$$
R_i^2/p^e=a_i/h_i\in\mathcal O_J,\qquad
p^k C_i=(w_i p^k C_i)/w_i\in\mathcal O_J.
$$

The order of clearing denominators matters. If $e>0$ and one already
has $a_i R_i^{-2}\in\mathcal O$, then $h_i$ vanishes modulo $J$.
One must allow cancellation with $p^e$ before clearing the denominator.

For weights $c$ and nodes $z$ in the residue field, form the matrix

$$
H_r(c,z)_{uv}=\sum_{i=1}^K c_i z_i^{u+v},\qquad 0\le u,v<r.
$$

If $S$ is the support of $c$, this matrix factors as
$V\operatorname{diag}(c_i)_{i\in S}V^{\mathsf T}$ with
$V_{ui}=z_i^u$ for $i\in S$. Thus a nonzero determinant forces
$|S|\ge r$. The rank bound requires no distinctness assumption on the nodes.

**Sufficient condition.** Suppose at each place $s$ there are nodes
$z,y$ and sizes $r_s,q_s$ with both $\det H_{r_s}(c,z)\ne 0$ and
$\det H_{q_s}(b,y)\ne 0$. If

$$
\sum_s \big((K-r_s)+(K-q_s)\big)<K,
$$

then one nontrivial twist satisfies both local bounds at every
specified place.

Indeed, the two tests at $s$ exclude at most $K-r_s$ and $K-q_s$
indices respectively. Their union over all places misses an index $i$.
For that index the local calculation above gives $Y_i/p\in\mathcal O_J$
at every place. The identity twist has $Y=1$, so it cannot qualify.
Any one of these places now rules out an integral $b/Y_i^2$ for every
squarefree positive integer $b$.

The strict inequality is sharp for the counting argument. With two
candidates at one place, the weight vectors $(1,0)$ and $(0,1)$ over
$\mathbb F_2$ each give a nonzero determinant of size one, yet their
supports are disjoint. This example concerns abstract weights only.

The arithmetic question remains open here. One must produce candidates
and clearing factors for the actual Hecke and compression data that
give nonzero determinants of sufficient sizes. The test alone also
gives no bound on the total gain needed for a global construction.
