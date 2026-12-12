import LengthGrowth.ActualFlow.EdgePair
import LengthGrowth.ActualFlow.EdgePrimitive

/-! Negative-time data vanish on the flat chart. After removing the source
the spatial square identity makes the weighted energy dissipative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} {η : ℝ} {A : V →L[ℂ] H}
  {p : Time V} {q : Time H} {g : Forcing}

def rateFn (η : ℝ) (p : Time V) (q : Time H) (t : ℝ) : H := q t + η • (p t).val 0

theorem rate_mem (η : ℝ) (p : Time V) (q : Time H) :
    MemLp (rateFn η p q) 2 volume :=
  (Lp.memLp q).add (((readJet V 0).comp_memLp' (Lp.memLp p)).const_smul η)

theorem Response.primitive (h : Response A η g p q) :
    ∃ U : ℝ → H, Continuous U ∧ U =ᵐ[volume] (fun t => (p t).val 0) ∧
      ∀ s t, U t - U s = ∫ r in s..t, rateFn η p q r :=
  weak_primitive ((readJet V 0).comp_memLp' (Lp.memLp p)) (rate_mem η p q) h.weak

theorem flat_dissipates (hη : η ≤ 7/16) (d : E) :
    (inner ℂ (d.val 0) (evenA d + η • d.val 0)).re ≤ 0 := by
  have e := jet_energy (-(η:ℂ)) d.val d.property.1 (.inr d.property.2)
  change inner ℂ (d.val 0) (-(η:ℂ) • d.val 0 - evenA d) = _ at e
  rw [neg_smul,Complex.coe_smul] at e
  change inner ℂ (d.val 0) (-(η • d.val 0) - evenA d) = _ at e
  rw [show -(η • d.val 0) - evenA d = -(evenA d + η • d.val 0) by abel,inner_neg_right] at e
  let a := ‖d.val 2 + (5/4:ℂ) • d.val 0‖
  have simp_re : -(inner ℂ (d.val 0) (evenA d + η • d.val 0)).re =
      (-η + 7/16) * ‖d.val 0‖^2 + a^2 := by
    rw [← Complex.neg_re, e]
    conv_rhs => rw [← Complex.ofReal_re ((-η + 7/16) * ‖d.val 0‖^2 + a^2)]
    push_cast
    rfl
  exact neg_nonneg.mp (le_trans (add_nonneg
    (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) simp_re.ge)

theorem Response.negative {p : Time E} (h : Response evenA η g p q)
    (hη : η ≤ 7/16) {U : ℝ → H} (hu : U =ᵐ[volume] fun t => (p t).val 0) :
    ∀ᵐ t ∂volume, t ≤ 0 → (inner ℂ (U t) (rateFn η p q t)).re ≤ 0 := by
  filter_upwards [hu,h.rhs] with t ht he
  intro hneg
  rw [ht,rateFn,he,data,indicator_of_notMem (show t ∉ Ioi 0 from not_lt.mpr hneg),zero_add]
  exact flat_dissipates hη (p t)

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.Response.primitive
#print axioms LengthGrowth.RotatingFront.Rows.Edge.Response.negative
