# Bombieri’s size-versus-vanishing comparison

The citation at the end of [the introduction to `MainInequality.lean`](../src/New/Reduction/MainInequality.lean#L70-L79) is to Enrico Bombieri, [*Counting points on curves over finite fields*](https://www.numdam.org/article/SB_1972-1973__15__234_0.pdf#page=3), Séminaire Bourbaki, exposé 430 (June 1973, published 1974), pp. 234–241. The conceptual comparison is on printed p. 235; the construction and the count in (7) are on [pp. 238–239](https://www.numdam.org/article/SB_1972-1973__15__234_0.pdf#page=6).

Bombieri explains Stepanov’s method by constructing a nonzero rational function with a controlled pole budget. The key linear map replaces a Frobenius pullback with its value on the diagonal. A dimension comparison gives a nonzero element of the kernel. At Frobenius fixed points away from the allowed pole, that function vanishes; the power structure gives the required multiplicity. Since the degrees of its zero and pole divisors agree, the pole budget bounds the number of fixed points.

The Lean proof uses a different quantity. In [`New.star_inequality`](../src/New/Reduction/MainInequality.lean#L91-L147), write $d$ for the target dimension, $A$ for `mainAmount`, $R$ for `m * totalRemainder`, $E$ for `sizeError`, and $I$ for `indexBudgetPerDim`. It finds $n \le d$ independent integral target forms with squared lengths at most $\exp(A-R+E)$. Hadamard bounds their logarithmic squared covolume by $n(A-R+E)$, and the translate count bounds the index term by $dI$. The lower bound `integral_forms_long` on the **same family** gives
$$
d(A-3E) \le n(A-R+E)+2dI.
$$
The factor of two comes from the two Gram variables, not from the number of embeddings. Since $A+E\ge0$, replace $n(A+E)$ by at most $d(A+E)$ to get $nR\le d(4E+2I)$. The near-full-rank estimate supplies $d\le 2n$ for the final division.

The analogy is that arithmetic constraints force a lower bound on a constructed object whose size is controlled from above. The curve argument counts zeros and poles; the GRH proof bounds lattice quantities. The citation is not a claim that the Lean proof invokes Bombieri’s theorem.
