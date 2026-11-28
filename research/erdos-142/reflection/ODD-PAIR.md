# When two reflected points create an odd arithmetic progression

Let k = 2h+1 be an odd length and C a finite set of integers symmetric about zero, with zero absent. Suppose r>0 is missing and either r or −r may be adjoined separately while preserving k-term-progression-freeness.

Adjoining both r and −r creates a k-term progression exactly when there is a positive integer t for which the list t, 3t, …, kt contains r among its first h entries and every other entry belongs to C. In particular, for every such missing radius r, there is a positive occupied multiple b of k satisfying kr ≤ (k−2)b. The choices can be made injectively across all obstructed radii.

Indeed, a new progression must use both signs of r. The distance between their indices must be odd, as an even index distance would put zero between them as a member of the progression. Write the distance as 2w+1. The common difference must then equal 2t for an integer t, and r=(2w+1)t. On at least one side of the gap straddling zero there are h+1 terms, so every odd level through kt occurs with at least one sign. Reflection gives the other sign. Conversely, those levels and the added pair give a progression with difference 2t starting at −kt.

Assign b=kt to an obstruction. Two different missing radii assigned to the same t would each require the other radius already to be present, a contradiction. An integer or half-integer center in an ordinary interval is covered by subtracting the center in doubled coordinates.

The pinned Lean kernel verified all three theorems in OddPair.lean. The file imports FivePair.lean for its reflection lemma. The axiom reports use propext, Classical.choice and Quot.sound.
