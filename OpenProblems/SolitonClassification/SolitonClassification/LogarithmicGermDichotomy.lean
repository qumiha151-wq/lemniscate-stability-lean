import SolitonClassification.LogarithmicCurvatureDescent

noncomputable section
open Set Filter Metric Function Complex
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- At each point of the logarithmic half-plane a single full turn fixes the scalar
germ exactly when the entire branch descends meromorphically to the base disk. -/
theorem LogCurvatureBranch.descends_iff_first_turn {A a b x R} (L:LogCurvatureBranch A a b x R)
    (ap:0<a) (rp:0<R) {z:ℂ} (hz:z∈logDisk R) :
    (∃G:ℂ→ℂ,(∀y∈ball x R,MeromorphicNFAt G y) ∧ (∀y∈ball x R,y≠x → A.admits y G) ∧
      ∀u∈logDisk R,L.value u=G (x+Complex.exp u)) ↔ L.turnGerms z 0=L.turnGerms z 1 := by
  constructor
  · rintro ⟨G,_,_,rep⟩
    apply Germ.coe_eq.mpr
    filter_upwards [(logDisk_open R).mem_nhds hz] with t ht
    rw [rep _ ((shift_mem_logDisk R t 0).mpr ht),rep _ ((shift_mem_logDisk R t 1).mpr ht)]
    simp only [Complex.exp_add,exp_nat_turn,mul_one]
  · exact fun same=>L.descends_of_repetition ap rp hz (i:=0) (j:=1) zero_lt_one (Germ.coe_eq.mp same)

#print axioms LogCurvatureBranch.descends_iff_first_turn
end ClosedSimilarity.CurvatureContinuation

