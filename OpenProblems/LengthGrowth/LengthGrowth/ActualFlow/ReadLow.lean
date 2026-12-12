import LengthGrowth.ActualFlow.ReadBase
import LengthGrowth.ActualFlow.ReadEvery
import LengthGrowth.ActualFlow.ReadNorm
import LengthGrowth.ActualFlow.ReadMode

/-! The two low derivatives of the physical perturbation, with the weight
removed and both correction modes included. The representatives are
jointly continuous up to time zero. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

theorem Response.read_all (P : Response a R η C K ρ k w v) (hR : 1 ≤ R)
    (hw : 0 ≤ a.w) (g : Forcing) {t : ℝ} (ht : 0 ≤ t) :
    ReadTrace (lengthAt R a.w t) (P.U g t) := by
  have hl := length_cont R a.w
  have hi (s : ℝ) := hR.trans (length_min hw R s)
  have hc := continuous_pi_iff.mp (P.regular g).2.1
  have h₂ := P.second_cont g
  have hv := read_every (f := fun s => readValue (lengthAt R a.w s) (P.U g s 2)) hl hi
    (hc 0) (readValue_joint hl h₂) ((P.read_ae g).mono fun _ hh => hh.value) ht
  have hs := read_every (f := fun s => readSlope (lengthAt R a.w s) (P.U g s 2)) hl hi
    (hc 1) (readSlope_joint hl h₂) ((P.read_ae g).mono fun _ hh => hh.slope) ht
  exact ⟨hv,hs⟩

def readLow (L : ℝ) (U : Fin 3 → H) (i : Fin 2) :=
  if i = 0 then readValue L (U 2) else readSlope L (U 2)

theorem readLow_cont (L : ℝ) (U : Fin 3 → H) (i : Fin 2) :
    Continuous (readLow L U i) := by
  unfold readLow
  split
  · exact readValue_cont _ _
  · exact readSlope_cont _ _

theorem ReadTrace.low {L : ℝ} {U : Fin 3 → H} (h : ReadTrace L U) (i : Fin 2) :
    ReadsOn L (readLow L U i) (U i.castSucc) := by
  fin_cases i
  · exact h.value
  · exact h.slope

theorem ReadTrace.norm {L : ℝ} {U : Fin 3 → H} (h : ReadTrace L U) (i : Fin 2) :
    endNorm L (readLow L U i) ≤ ‖U‖ :=
  (read_norm _ (h.low i)).trans (norm_le_pi_norm _ _)

theorem ReadTrace.norm_sub {L : ℝ} {U V : Fin 3 → H}
    (h : ReadTrace L U) (j : ReadTrace L V) (i : Fin 2) :
    endNorm L (readLow L U i - readLow L V i) ≤ ‖U-V‖ :=
  (read_norm_diff _ _ (h.low i) (j.low i)).trans (norm_le_pi_norm (U-V) _)

namespace Response

variable (P : Response a R η C K ρ k w v)

def path (g : Forcing) (i : Fin 2) (t x : ℝ) :=
  Real.exp (-η*t) * readLow (lengthAt R a.w t) (P.U g t) i x +
    modeJet R a.w C w v (P.z g) i.val t x

theorem path_cont (m : Modes R M N a.w η w v) (g : Forcing) (i : Fin 2) :
    Continuous (Function.uncurry (P.path g i)) := by
  have h : Continuous (fun z : ℝ × ℝ => readLow (lengthAt R a.w z.1) (P.U g z.1) i z.2) := by
    by_cases he : i = 0
    · simp only [readLow,he,if_true]
      exact readValue_joint (length_cont R a.w) (P.second_cont g)
    · simp only [readLow,he,if_false]
      exact readSlope_joint (length_cont R a.w) (P.second_cont g)
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul h).add
    (m.mode_cont _ _ _ (by omega))

theorem path_deriv (m : Modes R M N a.w η w v) (g : Forcing) (t x : ℝ) :
    HasDerivAt (P.path g 0 t) (P.path g 1 t x) x :=
  ((readValue_deriv (lengthAt R a.w t) (P.U g t 2) x).const_mul (Real.exp (-η*t))).add
    (m.mode_deriv C (P.z g) 0 (by decide) t x)

theorem path_ends (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) {t : ℝ} (ht : 0 ≤ t) :
    P.path g 0 t 0 = 0 ∧ P.path g 1 t (lengthAt R a.w t) = 0 := by
  change Real.exp _ * readValue _ _ 0 + modeJet _ _ _ _ _ _ 0 t 0 = 0 ∧
    Real.exp _ * readSlope _ _ _ + modeJet _ _ _ _ _ _ 1 t _ = 0
  rw [readValue_left,readSlope_right,m.mode_left C (P.z g) hR 0 (mul_nonneg hw ht),
    m.mode_right C (P.z g) hR hw ht]
  simp

end Response

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.read_all
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_ends
