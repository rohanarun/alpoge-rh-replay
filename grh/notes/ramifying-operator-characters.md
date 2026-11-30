# Joint characters of the ramifying operator

In `ShortColumns`, the central translations $T_w$ on complex source forms commute and satisfy $T_w^h=1$ for $h=N-1$. The ramified subspace is the image of $R=\prod_{w\in I}(1-T_w)$ when $I$ consists of all the chosen places. The proof bounds the codimension by summing the fixed-space dimensions. The following calculation identifies the overlap that sum discards. [Definitions and dimension estimates](../src/New/UpperBound/Size/ShortColumns.lean)

On a finite-dimensional complex space $V$, define $P_w=h^{-1}\sum_{a=0}^{h-1}T_w^a$. Each $P_w$ projects onto $\operatorname{Fix}(T_w)$. Since $x^h-1$ has simple roots, the commuting translations are simultaneously diagonalizable. A joint eigenvector survives $R$ exactly when **each** of its eigenvalues differs from one. Thus $\prod_w(1-P_w)$ is the projection onto $\operatorname{im}R$. Expanding its trace gives

$$
\dim\operatorname{im}R=
\sum_{J\subseteq I}(-1)^{|J|}
\dim\bigcap_{w\in J}\operatorname{Fix}(T_w).
$$

The empty intersection means $V$. For a nonempty $J$, its term before the sign is $h^{-|J|}\sum_{a\in\{0,\ldots,h-1\}^J}\operatorname{tr}(\prod_{w\in J}T_w^{a_w})$. This expresses the correction in joint translation traces without assuming the generators are independent.

Consider translations on functions on $(\mathbb Z/4)^2$. Translation by either standard generator fixes a four-dimensional space. For the two standard generators together the common fixed space consists of constants, so the surviving dimension is $16-4-4+1=9$. If both operators are translation by the first generator, the individual fixed dimensions stay four and the common fixed dimension becomes four, giving $12$ survivors. These permutation representations test the operator estimates without imposing extra hypotheses on the global source forms.

The same example tests the cost of using the integral operator $R$ on short generators. The integer-valued function $u(x,y)=(-1)^{x+y}$ satisfies $T_1u=T_2u=-u$, so $Ru=4u$. Its squared absolute value at every point grows by $16$. More generally, for even $h$ on $(\mathbb Z/h)^f$, the sign character of the sum of the coordinates gives growth $4^f$. A joint eigencharacter attains the factor exactly when all its translation eigenvalues equal $-1$, since $|1-\lambda|=2$ only at $\lambda=-1$ on the unit circle. Thus the sign example attains the archimedean factor of `isShort_ramifyingOp` under the translation hypotheses alone. The character projectors compute dimensions over $\mathbb C$; the integral short-column construction uses the differences $1-T_w$ themselves. [Short-column construction](../src/New/UpperBound/Size/ShortColumns.lean) · [Role in Theorem B](theorem-b-ramification-and-spanning.md)
