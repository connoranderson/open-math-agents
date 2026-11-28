# Seven-term progressions in the cyclic group of order 49

The largest seven-term-progression-free subset of the cyclic group of order 49 has **36 elements**. The set of residues whose two base-seven digits are both in {0,1,2,3,4,5} attains the bound. Every nonzero step in this group has order 7 or 49, so the seven positions of a nonconstant seven-term progression are distinct.

To bound the cardinality, suppose a complement had at most 12 elements. Every residue class modulo seven contains a missing point, since the class itself is a progression with step seven. Choose a missing point in class zero and one in class one. Their difference is a unit modulo 49. An invertible affine change of variable puts the two missing points at zero and one. The remaining ten holes would have to hit all cyclic progressions which avoid those two points. A 5,369-node covering certificate rules this out. Its leaves exhibit either an uncovered progression or a family of pairwise disjoint remaining sets too large to cover. The search identifies 1,036 distinct cyclic progression sets.

## All prime squares

For every prime p, the largest subset of ℤ/(p²) avoiding a p-term progression with nonzero step has **(p−1)² elements**. The map from a digit pair (x,y) to x+p y is a bijection from the affine plane over 𝔽ₚ onto ℤ/(p²), with the low digit represented in [0,p−1]. A vertical line maps to a cyclic progression with step p. A line y=u x+v maps, as x ranges from 0 to p−1, to the progression starting at p v with step 1+p u. The complement of a progression-free set therefore meets every line. The planar blocking-set theorem gives at least 2p−1 complementary points. The set of residues for which both digits are nonzero attains the bound. A unit step visits every low digit, while a nonzero multiple of p visits every high digit.

Blocking.lean includes a proof of the blocking-set theorem over every finite field. The classical result is due independently to Jamison and to Brouwer and Schrijver. PrimeSquare.lean checks the reduction to the affine plane, the digit construction and the extremal equality. Compile DigitDef.lean, Blocking.lean and PrimeSquare.lean in the pinned environment. The kernel axiom report is in prime-check.txt. The earlier finite covering computation above independently verifies the case p=7. [Brouwer and Schrijver, *The blocking number of an affine space* (1978)](https://ir.cwi.nl/pub/9858)

## Transfer to intervals

Let S be a set of residues modulo m containing no k-term progression with nonzero step. For composite m the condition includes nonzero steps whose order is less than k. For each j in S choose an arbitrary finite set Aⱼ of nonnegative integers. The union of the sets m Aⱼ+j has cardinality Σⱼ |Aⱼ|. It is free of nonconstant integer k-term progressions if and only if every Aⱼ is. This holds for every k≥2 and m≥1. Projecting a prospective progression modulo m forces the step to be divisible by m. All its terms then lie in one fiber, where integer division recovers the quotient progression. The construction can be applied repeatedly with different choices of fibers.

For N=49q+t with 0≤q≤5 and 0≤t≤6, the sharp maximum among seven-term-progression-free subsets of [1,N] supported on a cyclic seven-term-progression-free digit set modulo 49 is **36q+t**. Digits are indexed by the residues of x−1. There are q complete blocks and at most t extra positions, and the 36-element digit set contains residues zero through five. In these intervals every possible nonzero step has size below 49, so the construction is progression-free in the integers.

This ceiling is 110 at N=149 and 111 at N=150. Consequently any 111-point set in [1,149], or 112-point set in [1,150], contains a nonconstant cyclic progression in its digit support modulo 49. The seven occupied residues can be represented by integer points which do not form an arithmetic progression. The unrestricted maximum at 149 is 111. [Witness and original published upper input](../README.md)

## Reproduction

The Lean files use the pinned formal-conjectures environment, Seven.lean from the parent directory and Cover.lean from its kernel subdirectory. Make the compiled modules available on LEAN_PATH. Compile in this order:

1. DigitDef.lean and CyclicEdges.lean
2. CyclicCheck.lean and CyclicCore.lean
3. Interval.lean and Transfer.lean
4. Result.lean

Result.lean exports cyclic49, sharp_prefix and forced_cyclic_pattern. Transfer.lean exports pack_free_iff and card_pack. The axiom check reports only propext, Classical.choice and Quot.sound.

CyclicEdges.lean and CyclicCheck.lean already contain the full certificate. To regenerate them in a temporary directory, copy the two Python scripts there, run `python3 cyc_tree.py 49 37` followed by `python3 build_certificate.py`, and compare them with the checked-in files. The kernel verifies all edge labels and every branch independently.
