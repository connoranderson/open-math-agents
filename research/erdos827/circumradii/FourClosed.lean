import FourLink10

/-! Every seven-vertex direction model has a quartet with six unpaired chords. -/
namespace SevenDirections.Certified
theorem excluded {G : Type*} [AddCommGroup G] (m : Model G) : False := (verified209 (G:=G)).cexcluded m
end SevenDirections.Certified
#print axioms SevenDirections.Certified.excluded
