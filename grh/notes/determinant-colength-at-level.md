# The determinant in the colength bound at the level prime

In `colengthDvd_integralFormsAt_diagPointN`, evaluation gives coordinates indexed by a class representative and a tableau. The diagonal matrix multiplies coordinate $i$ by $N^{w_i}$, where $w_i$ is the sum of its tableau weights over the embeddings. Its determinant is $N^{\sum_i w_i}$. The proof uses this single exponent for every finite family of forms, even a family longer than the coordinate list. [Diagonal matrix and pullback](../src/New/UpperBound/Divisibility/ColengthAtLevel.lean#L122-L141)

### A two-coordinate calculation

Take the discrete valuation ring $O=\mathbb Z_{(3)}$, the ambient module $M=O^2$, and $L=3O\oplus9O$. For a list $v_1,\ldots,v_n$ in $M$, map $O^n$ to $M/L$ by sending its standard basis to their residue classes. Call its image $H$. A matrix takes this family into $L$ exactly when every row belongs to the kernel $K$. The finite-index submodule $K$ is free of rank $n$. A basis matrix of $K$ has determinant of valuation $\log_3 |H|$ by Smith normal form. Any matrix of rows in $K$ factors through this basis matrix, so no smaller valuation can work for this particular family.

For the family $(1,0),(0,1),(1,1)$ the image is all of $M/L$ and has order $27$. A witness is

$$
\begin{pmatrix}3&0&0\\0&9&0\\-1&-1&1\end{pmatrix}.
$$

Its transformed rows give $(3,0),(0,9),(0,0)$. The determinant is $27$. Appending another vector from $M$ cannot increase the required exponent since the image already fills the quotient.

For $(1,1),(1,4)$ the image has order $9$. The first residue class has order $9$, and the second is four times the first. The matrix

$$
\begin{pmatrix}9&0\\-4&1\end{pmatrix}
$$

has determinant $9$ and gives $(9,9),(-3,0)$. This exhibits the direction of divisibility in `ColengthDvd`: the witness determinant divides the common bound $27$. Different families can attain different divisors. [Definition and determinant lemma](../src/New/Reduction/Lattices/Colength.lean#L31-L40) · [Smith-form argument](../src/New/Reduction/Lattices/Colength.lean#L158-L189)

In the source-form argument the evaluation map can likewise have smaller image modulo the diagonal lattice. Pulling the determinant estimate back therefore gives an upper bound. Iterating the up operator then yields $e\le m f b\,\dim_{\mathbb C}\mathrm{SourceForm}$. The two-coordinate calculation explains the local determinant input to that iteration. [Iterated bound](../src/New/UpperBound/Divisibility/ColengthAtLevel.lean#L206-L247) · [Use in local divisibility](../src/New/UpperBound/Divisibility/LocalDivisibility.lean#L476-L488)
