# Computing the vector theta kernel in nonorthogonal coordinates

Fix the adelic argument $g$. At a finite representative $h$, the linear functional $L_h(\xi)=\mathrm{conjKernel}(g,h,\xi)$ has coefficient column $a_h$ with entries $L_h(e_i)$, so $L_h(\xi)=a_h^t\xi$. Write the positive Hermitian Gram pairing as $H(x,y)=x^*Gy$, with $*$ the conjugate transpose. The unique vector satisfying $H(t_h,\xi)=L_h(\xi)$ is

$$t_h=G^{-1}\overline{a_h}.$$

This is the inverse Gram matrix and conjugation in `vectorKernel`. Placing $t_h$ in the second argument gives $\overline{L_h(\xi)}$, the unconjugated theta value at the starred input. [Both pairing identities](../src/New/Determinant/Norms/VectorKernel.lean)

Under a change of basis $\xi=S\xi'$, the matrices are $G'=S^*GS$ and $a'_h=S^t a_h$. Direct substitution gives $t'_h=(G')^{-1}\overline{a'_h}=S^{-1}t_h$. The functional and its representing vector therefore have different coordinate transformations even when written as columns.

For a two-class calculation, give class $h$ mass $w_h$ and use $\langle x,y\rangle=\sum_h w_h H(x_h,y_h)$. The descent functional at $g$ is $D\xi=\sum_h w_h a_h^t\xi_h$. Its adjoint for the standard scalar inner product satisfies $D^*z=(zt_h)_h$, hence $DD^*z=(\sum_h w_h a_h^tG^{-1}\overline{a_h})z$. Each class mass occurs once because the source inner product already carries that mass. [Descent identity](../src/New/Determinant/Norms/VectorKernel.lean)

Take $G=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ and the following column coordinates, displayed as pairs.

| $w_h$ | $a_h$ | $t_h$ | $\xi_h$ | $L_h(\xi_h)$ |
|---|---|---|---|---|
| $1/2$ | $(1+i,2-i)$ | $(-i,1+i)$ | $(1-i,2i)$ | $4+4i$ |
| $1/3$ | $(i,-1)$ | $((1-2i)/3,(-2+i)/3)$ | $(2,1+i)$ | $-1+i$ |

The weighted descent is $(5+7i)/3$ and the squared norm of the functional is $22/9$. For the shear $S=\left(\begin{smallmatrix}1&i\\0&1\end{smallmatrix}\right)$ the new Gram matrix is $\left(\begin{smallmatrix}2&1+2i\\1-2i&4\end{smallmatrix}\right)$. The same two scalars result in those coordinates. This finite-dimensional example tests the fixed-$g$ pairing and its adjoint. The global lift also integrates over the other adelic variable with its own normalization.
