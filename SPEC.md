# An algebraic IR for numerical certificates

A certificate describes two sets of tensors depending on the same parameter. Its claim is that some value of the parameter makes the first set a subset of the second. This document specifies the exact mathematical statement that a numerical implementation would have to establish.

## Scalars and coordinates

The three scalar sorts are the integers, reals and complex numbers. A scalar expression is a finite syntax tree. Its variables are coordinates and coefficients supplied by its enclosing tensor construction. The table lists the scalar operations.

| Sort | Operations | Interpretation |
| --- | --- | --- |
| All three | Negation, addition, subtraction, multiplication, division, natural powers | Ordinary arithmetic, with the division conventions below. The exponent may be a literal or a computed integer expression converted by `NatExpr.ofInt`. The conversion sends negative integers to zero. The zeroth power is one. |
| Integer | Integer literals, remainder, δ | δ(0) = 1 and δ(n) = 0 for every other integer. |
| Real | Integer embedding, π, sin, cos, exp, log, sqrt | Exact real functions with the domain conventions below. |
| Complex | Real embedding, pair of reals, real part, imaginary part | The pair (a,b) represents a + bi. The explicit casts are `Expr.toReal` (ℤ → ℝ) and `Expr.toComplex` (ℝ → ℂ). Their composition embeds an integer in ℂ. |

Integer division and remainder are Euclidean. For b ≠ 0, a = b(a / b) + (a % b) and 0 ≤ a % b < |b|. At b = 0, a / 0 = 0 and a % 0 = a. In the real and complex sorts, x / 0 = 0. We use mathlib's total real functions, so sqrt(x) = 0 for x < 0, log(0) = 0, and log(x) = log(|x|) for x ≠ 0. A certificate using the ordinary positive-domain logarithm must ensure its arguments are positive on the domain of interest.

A selector is an integer expression. For example, δ(i−j) selects equal coordinates. Selectors can depend on integer-valued entries, as in the sparse example below. They embed into real or complex arithmetic when used as weights. Wraparound is expressed by an explicit integer remainder. Scalar syntax has no comparison or branch on real values. The real order enters at the boundary of a region.

## Tensors and finite sums

A tensor type consists of a scalar sort and a static list of natural extents s = [d₁,…,dᵣ]. Its coordinates form the finite product I(s) = ∏ₐ {0,…,dₐ−1}. A tensor assigns one coefficient to each coordinate. The empty shape has a single coordinate, so it represents a scalar. A shape with a zero extent has no coordinates. A tensor signature is an ordered list of tensor types, which may have different sorts, ranks and shapes.

Input tensors arrive in signature order. There are two ways to produce another tensor.

1. `range(k)` has integer sort, shape [k], and value i at coordinate i.
2. A sum specifies an output type, an ordered list of source tensors A₁,…,Aₕ and a scalar expression f of the output sort. For each output coordinate o, its coefficient is

$$
B[o]=\sum_{(u_1,\ldots,u_h)\in I(s_1)\times\cdots\times I(s_h)}
 f(o,u_1,A_1[u_1],\ldots,u_h,A_h[u_h]).
$$

Each occurrence of a source supplies an independent coordinate, including repeated occurrences of the same tensor. With no sources, the product has one empty tuple and the result is f(o). A source with a zero extent makes the sum zero. An empty output has no coefficients to evaluate. Finite summation uses exact addition in the output sort.

A tensor map is a finite sequence of bindings followed by an ordered return. Each binding names a range or sum and may reference inputs and earlier bindings. A return can select zero or more tensors and can repeat them. This gives shared intermediate results, projection, and sequential composition. Every map and summand can be inspected as first-order data after elaboration.

## Regions and certificates

Fix a witness tensor type P and an input signature T. A region supplies a tensor map R with input signature P :: T and a finite list of real output tensors. For a witness p, define

$$
S_R(p)=\{x\in T : \forall j\;\forall u\in I(s_j),\quad R(p,x)_j[u]>0\}.
$$

Here x ∈ T denotes a tuple of concrete tensors of the prescribed types. Positivity is strict. A region with no residual outputs contains every input. A residual with no entries contributes a vacuous condition.

A certificate C is a pair of regions I and O. Its interpretation is the Lean proposition

$$
\exists p : P,\quad \forall x\in T,\quad x\in S_I(p)\Longrightarrow x\in S_O(p).
$$

The same p must work for every x. A witness making the premise empty satisfies this statement. A claim requiring a nonempty premise needs a separate nonemptiness condition.

## Writing tensor maps

Write each input as `name : type` in the `tensorMap` header. The list after `→` specifies the output types in the order of `yieldTensors`.

A source listed once in a sum can bind its entry under its own name. For example, `∑ᵀ over [fitted[i]] => fitted * fitted` sums the squares of a real vector’s entries. Write a rank-zero source directly, as in `∑ᵀ over [value, ε] => value + ε`. Lean checks that each bare source has empty shape. Scalar sums may omit the empty output coordinates `()`. Use distinct aliases when reading the same tensor twice, as in `∑ᵀ over [A[i,j] as a, A[j,i] as b] => a * b`. An alias also resolves a collision with an index name.

The notation `|x|` gives the real magnitude of an integer, real or complex scalar expression. For a complex entry it expands to `Expr.sqrt (x.re ^ 2 + x.im ^ 2)`.

Expressions coerce from integer to real and from real to complex. The integer zero indicator `δ[m]` evaluates to 1 at zero and 0 elsewhere. For example, `δ[fitted] * |periodRate| * coord` multiplies the real factors by the indicator of an integer flag.

This matrix multiplication is the Lean source from the auxiliary module. Here A has shape [m,k], B has shape [k,n], and each repeated coordinate name imposes equality with its first occurrence.

```lean
tensorMap [A : matrix m k, B : matrix k n] → [matrix m n] =>
  letTensor C : matrix m n :=
    ∑ᵀ (u,v) over [A[u,j] as a, B[j,v] as b] =>
      a * b;
  yieldTensors [C]
```

At output (u,v), the surviving terms select row u of A, column v of B and a common inner index j. Thus C[u,v] = ∑ⱼ A[u,j] B[j,v], including the case k = 0. The theorem `matmul_apply` proves this identity for arbitrary dimensions and entries.

For a sparse matrix, let rows and cols be integer vectors and vals a real vector, each of length nnz. Repeating p identifies the three storage positions. Their entries row and col are matrix coordinates.

```lean
tensorMap [rows : vector .int nnz, cols : vector .int nnz, vals : vector .real nnz] → [matrix m n] =>
  letTensor dense : matrix m n :=
    ∑ᵀ (i,j) over [rows[p] as row, cols[p] as col, vals[p] as a] =>
      a * δ[row, i] * δ[col, j];
  yieldTensors [dense]
```

`δ[i, j]` is the integer equality indicator in the scalar sort required by the summand. It tests whether the difference of the indices is zero. The explicit factors match the stored row and column to the output. The coefficient at (i,j) is the sum of all values stored at that pair. Duplicate coordinates accumulate. An out-of-range coordinate matches no output position. The theorem `sparseToDense_apply` proves the entrywise formula for all shapes and sparse inputs.

## Composing inclusions

At a fixed witness p, inclusions A(p) ⊆ B(p) and B(p) ⊆ C(p) compose. For union, if I₁(p) ⊆ O₁(p) and I₂(q) ⊆ O₂(q), then I₁(p) ∪ I₂(q) ⊆ O₁(p) ∪ O₂(q). The witnesses p and q may be chosen independently. Requiring p = q needs an additional common-witness hypothesis. The auxiliary union lemma states this at the level of interpreted sets. Encoding the pair as one witness tensor would additionally require specifying its representation.

A paper with independent obligations can collect them with `CertificateBundle.ofList [c₁.pack, c₂.pack]`. A theorem taking `(w : MyBigCertificate.witness)` receives one parameter and its universal inclusion proof for each list entry. Different entries may have different input signatures. Bundles and their witnesses both support append.

`Slot Γ t` records a particular occurrence of t in Γ. Two tensors of the same type can be selected independently. `Tuple.get` uses this typed position to recover a value of the requested type without a cast.

## Lean files and build

| File | Contents |
| --- | --- |
| [Contract.lean](NumericalCertificates/Contract.lean) | Typed variables, scalar expressions, tensor steps and maps, regions and certificates |
| [Real.lean](NumericalCertificates/Real.lean) | Exact interpretation in ℤ, ℝ and ℂ, entrywise positivity, and certificate validity in Prop |
| [DSL.lean](NumericalCertificates/DSL.lean) | Named tensor bindings, coordinate and coefficient binders, arithmetic notation and ordered returns |
| [Auxiliary.lean](NumericalCertificates/Auxiliary.lean) | Index indicators, cis, matrix and sparse examples, a proved example certificate, and inclusion lemmas |

Run `lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Fintype.Pi` and then `lake build` from the repository root. The toolchain and manifest pin Lean and mathlib to 4.36.0.
