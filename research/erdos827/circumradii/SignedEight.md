# Eight distinct squared parameters in general position

Let x₀<⋯<x₇ be positive. Define mᵢ=xᵢx₇₋ᵢ for i=0,1,2,3. If every five-element subset repeats a triangle value, one of these three conditions holds:

* m₀=m₁=m₃=1.
* m₀=m₂=m₃=1.
* m₁=m₂=m₃=1.

The finite proof uses the same weak comparisons between triangle values as the nonunit eight-magnitude theorem. It adds a third possible quartet sign for product exactly 1. An equality on a shared edge is then possible precisely for a unit quartet. The previous eight-magnitude theorem allows the proof to assume that at least one unit quartet exists. Seven magnitudes whose four-products are all on one side of 1 already give a rainbow five.

A remaining obstruction is a triple of unit quartets Q,R,Q△R with exactly two common indices between Q and R. The three pairs Q∩R, Q outside R, and R outside Q have positive square products a,b,c. Then ab=ac=bc=1 implies a=b=c=1. In the finite certificate only three such obstructions are used, exactly the three mirror-pair conditions above.

If the xᵢ are squares of eight parameters tᵢ selected from a general-position hyperbola configuration, any unit quartet has signed parameter product −1. Its parameter product could otherwise only be +1, which gives four concyclic points. Yet on Q,R,Q△R the product of all three signed quartet products is the square of the product of the six involved parameters. It cannot equal −1. This excludes all three alternatives, so eight distinct squares in a general-position configuration give a rainbow five regardless of the signs chosen.

The certificate retains 7,897 input clauses, 3,138 derived clauses and 48,559 propagation or contradiction steps. Lean checks the geometric comparisons and each propositional inference. [Finite conclusion](GPEightResult.lean) · [Signed-point theorem](GPEightTransfer.lean) · [Replay instructions](README.md#replay)
