import WedgeDefs

open Classical
set_option linter.unusedSimpArgs false
namespace LinkWedges
section
variable {κ : Type*} [DecidableEq κ]

def hit (x y : κ) : ℕ := if x = y then 1 else 0

/-- A fixed opposite pair supplies one wedge for each joining edge of its own color. -/
def bridgeCount (a b c d e f : κ) : ℕ :=
  if a=b then hit a c + hit a d + hit a e + hit a f else 0

/-- Three opposite-edge matchings of a complete graph on four outer vertices. -/
def linkCenters (a b c d e f : κ) : ℕ :=
  bridgeCount a b c d e f + bridgeCount c d a b e f + bridgeCount e f a b c d

def linkCovered (a b c d e f : κ) : ℕ :=
  min 1 (bridgeCount a b c d e f) + min 1 (bridgeCount c d a b e f) +
    min 1 (bridgeCount e f a b c d)

/-- Some two of the three opposite-edge matchings form a monochromatic four-cycle. -/
def CyclicColors (a b c d e f : κ) : Prop :=
  (a=b ∧ c=d ∧ a=c) ∨ (a=b ∧ e=f ∧ a=e) ∨ (c=d ∧ e=f ∧ c=e)

/-- The assignment is 01,23,02,13,03,12. Each of four stars has at most two
edges of any one color. -/
def ChordCapColors (a b c d e f : κ) : Prop :=
  ¬(a=c ∧ a=e) ∧ ¬(a=d ∧ a=f) ∧ ¬(b=c ∧ b=f) ∧ ¬(b=d ∧ b=e)

theorem link_centers_le (a b c d e f : κ) (h : ChordCapColors a b c d e f) :
    linkCenters a b c d e f ≤ linkCovered a b c d e f +
      2 * (if CyclicColors a b c d e f then 1 else 0) := by
  classical
  by_cases hba : b = a
  · subst b
    by_cases hca : c = a
    · subst c
      by_cases hda : d = a
      · subst d
        by_cases hea : e = a
        · subst e
          by_cases hfa : f = a
          · subst f
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hfa : f = a
          · subst f
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfe : f = e
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
      ·
        by_cases hea : e = a
        · subst e
          by_cases hfa : f = a
          · subst f
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfd : f = d
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hed : e = d
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfd : f = d
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfd : f = d
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfe : f = e
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
    ·
      by_cases hda : d = a
      · subst d
        by_cases hea : e = a
        · subst e
          by_cases hfa : f = a
          · subst f
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfc : f = c
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hec : e = c
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfc : f = c
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfc : f = c
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfe : f = e
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
      ·
        by_cases hdc : d = c
        · subst d
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfc : f = c
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hec : e = c
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfc : f = c
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfc : f = c
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfe : f = e
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfc : f = c
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfd : f = d
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hec : e = c
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfc : f = c
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfd : f = d
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hed : e = d
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfc : f = c
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfd : f = d
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfc : f = c
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfd : f = d
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfe : f = e
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
  ·
    by_cases hca : c = a
    · subst c
      by_cases hda : d = a
      · subst d
        by_cases hea : e = a
        · subst e
          by_cases hfa : f = a
          · subst f
            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfb : f = b
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases heb : e = b
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfe : f = e
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
      ·
        by_cases hdb : d = b
        · subst d
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases heb : e = b
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfe : f = e
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfd : f = d
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases heb : e = b
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfd : f = d
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hed : e = d
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfd : f = d
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfd : f = d
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfe : f = e
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
    ·
      by_cases hcb : c = b
      · subst c
        by_cases hda : d = a
        · subst d
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases heb : e = b
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfe : f = e
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hdb : d = b
          · subst d
            by_cases hea : e = a
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases heb : e = b
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfe : f = e
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hea : e = a
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfd : f = d
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases heb : e = b
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfd : f = d
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hed : e = d
                · subst e
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfd : f = d
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfd : f = d
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfe : f = e
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
      ·
        by_cases hda : d = a
        · subst d
          by_cases hea : e = a
          · subst e
            by_cases hfa : f = a
            · subst f
              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hfb : f = b
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfc : f = c
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases heb : e = b
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfc : f = c
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hec : e = c
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfc : f = c
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfc : f = c
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfe : f = e
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
        ·
          by_cases hdb : d = b
          · subst d
            by_cases hea : e = a
            · subst e
              by_cases hfa : f = a
              · subst f
                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hfb : f = b
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfc : f = c
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases heb : e = b
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfc : f = c
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases hec : e = c
                · subst e
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfc : f = c
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfc : f = c
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfe : f = e
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
          ·
            by_cases hdc : d = c
            · subst d
              by_cases hea : e = a
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfc : f = c
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases heb : e = b
                · subst e
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfc : f = c
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hec : e = c
                  · subst e
                    by_cases hfa : f = a
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfb : f = b
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfc : f = c
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfa : f = a
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfb : f = b
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfc : f = c
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          by_cases hfe : f = e
                          · subst f
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                          ·
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
            ·
              by_cases hea : e = a
              · subst e
                by_cases hfa : f = a
                · subst f
                  simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hfb : f = b
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfc : f = c
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfd : f = d
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
              ·
                by_cases heb : e = b
                · subst e
                  by_cases hfa : f = a
                  · subst f
                    simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hfb : f = b
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfc : f = c
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfd : f = d
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                ·
                  by_cases hec : e = c
                  · subst e
                    by_cases hfa : f = a
                    · subst f
                      simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfb : f = b
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfc : f = c
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          by_cases hfd : f = d
                          · subst f
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                          ·
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                  ·
                    by_cases hed : e = d
                    · subst e
                      by_cases hfa : f = a
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfb : f = b
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          by_cases hfc : f = c
                          · subst f
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                          ·
                            by_cases hfd : f = d
                            · subst f
                              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                            ·
                              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                    ·
                      by_cases hfa : f = a
                      · subst f
                        simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                      ·
                        by_cases hfb : f = b
                        · subst f
                          simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                        ·
                          by_cases hfc : f = c
                          · subst f
                            simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                          ·
                            by_cases hfd : f = d
                            · subst f
                              simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                            ·
                              by_cases hfe : f = e
                              · subst f
                                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]
                              ·
                                simp_all [ChordCapColors, CyclicColors, linkCenters, linkCovered, bridgeCount, hit, eq_comm]

/-- Number of monochromatic triangle pairs on four vertices. -/
def quartetPairs (a b c d : κ) : ℕ :=
  hit a b + hit a c + hit a d + hit b c + hit b d + hit c d

private def triplet (a b c : κ) : ℕ := if a=b ∧ a=c then 1 else 0

/-- Each monochromatic triple of triangles permits each of its three as center. -/
def quartetWedges (a b c d : κ) : ℕ :=
  3 * (triplet a b c + triplet a b d + triplet a c d + triplet b c d)

theorem quartet_wedges_le (a b c d : κ) :
    5 * quartetWedges a b c d ≤ 12 * (quartetPairs a b c d - 1) := by
  classical
  by_cases hba : b = a
  · subst b
    by_cases hca : c = a
    · subst c
      by_cases hda : d = a
      · subst d
        simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
      ·
        simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
    ·
      by_cases hda : d = a
      · subst d
        simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
      ·
        by_cases hdc : d = c
        · subst d
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
        ·
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
  ·
    by_cases hca : c = a
    · subst c
      by_cases hda : d = a
      · subst d
        simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
      ·
        by_cases hdb : d = b
        · subst d
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
        ·
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
    ·
      by_cases hcb : c = b
      · subst c
        by_cases hda : d = a
        · subst d
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
        ·
          by_cases hdb : d = b
          · subst d
            simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
          ·
            simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
      ·
        by_cases hda : d = a
        · subst d
          simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
        ·
          by_cases hdb : d = b
          · subst d
            simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
          ·
            by_cases hdc : d = c
            · subst d
              simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]
            ·
              simp_all [quartetWedges, triplet, quartetPairs, hit, eq_comm]

end
end LinkWedges
