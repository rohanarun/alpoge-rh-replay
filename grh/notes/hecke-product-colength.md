# Where colength is lost in a product of scaled Hecke operators

The local divisibility argument applies `IsOntoUpToColength.prod` to an ordered list of marked places repeated $m$ times. It adds the individual costs at the single cutoff $j_p=\lceil 2mfa/p\rceil$. In the finite free model $M=\mathbb Z_p^r$ one can identify exactly when this addition is sharp. [Product lemma](../src/New/Reduction/Lattices/Colength.lean) · [Application to scaled Hecke operators](../src/New/UpperBound/Divisibility/LocalDivisibility.lean)

Put $Q=M/p^jM$, and write $A,B$ for the induced endomorphisms. Define $c_j(A)=\log_p[Q:AQ]$. If $A$ has Smith exponents $\lambda_i$, counting a zero diagonal entry as $+\infty$, then $c_j(A)=\sum_i\min(j,\lambda_i)$. This follows by taking the index in each cyclic summand. This is also the least exponent in the finite-family definition of `ColengthDvd` here. Indeed, for any family of $n$ vectors, pull back the quotient map to $\mathbb Z_p^n\to Q/AQ$. A basis of its kernel gives an admissible coefficient matrix whose determinant valuation is the length of the image, at most $c_j(A)$. A family consisting of a basis of $M$ attains that image length, forcing every admissible determinant to have valuation at least $c_j(A)$. The order of composition in the list is $AB=A\circ B$.

The intermediate subgroup $AQ$ gives $[Q:ABQ]=[Q:AQ][AQ:ABQ]$. The map $Q/BQ\to AQ/ABQ$ induced by $A$ is surjective and its kernel is $(BQ+\ker A)/BQ$. Thus

$$
c_j(AB)=c_j(A)+c_j(B)-
\log_p[\ker A:\ker A\cap BQ].
$$

The sum is exact precisely when $\ker A\subseteq BQ$. The kernel and image in this criterion are **both taken modulo $p^j$**. Even invertible rational operators can produce a nontrivial correction after reduction.

For an example valid at every prime and every $j\ge1$, take the following lifts to $M=\mathbb Z_p^2$.

$$
A=\begin{pmatrix}1&0\\0&p^j\end{pmatrix},\qquad
B=\begin{pmatrix}0&1\\p^j&0\end{pmatrix}.
$$

Modulo $p^j$, each image is the first coordinate line, while the kernels of $A$ and $B$ are the second and first coordinate lines, respectively. Consequently $AB=B$ and $BA=0$ on $Q$. Both individual costs are $j$. In the order $AB$ the correction is $j$ and the cost is $j$. In the order $BA$ the correction vanishes and the cost is $2j$.

These matrices test the general composition lemma. Its proof in Lean uses determinant divisibility for arbitrary finite families, so it also applies to the valuation-ring module of integral source forms without a finite free $\mathbb Z_p$ model. To improve the cost for the actual marked Hecke product by this calculation would require control of its successive kernels and images.
