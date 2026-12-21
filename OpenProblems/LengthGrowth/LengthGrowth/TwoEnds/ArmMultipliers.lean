import LengthGrowth.TwoEnds.OutwardEquation
import LengthGrowth.ActualFlow.JoinField

/-! # A bounded representation on three free coordinates before imposing boundary conditions -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

open Quarter

abbrev LowJet := Fin 3 → H

def lowJet : Jet →L[ℂ] LowJet := ContinuousLinearMap.pi
  (fun i : Fin 3 => ContinuousLinearMap.proj (Fin.castLE (by decide : 3 ≤ 5) i))

def pick (i : Fin 3) : LowJet →L[ℂ] H := ContinuousLinearMap.proj i

def tag : LowJet →L[ℂ] ℂ where
  toFun d := rep (d 0) (d 1) 0
  map_add' _ _ := rep_add _ _ _ _ 0 le_rfl
  map_smul' c _ := rep_smul c _ _ 0 le_rfl
  cont := (rep_cont 0 le_rfl).comp ((pick 0).continuous.prodMk (pick 1).continuous)

def BoundedFormula (f : LowJet → ℝ → ℂ) : Prop :=
  ∃ T : LowJet →L[ℂ] H, ∀ u, ⇑(T u) =ᵐ[half] f u

theorem BoundedFormula.add {f g : LowJet → ℝ → ℂ} (h : BoundedFormula f)
    (k : BoundedFormula g) : BoundedFormula (fun u s => f u s + g u s) := by
  obtain ⟨T,t⟩ := h
  obtain ⟨U,v⟩ := k
  refine ⟨T+U,fun d => ?_⟩
  filter_upwards [Lp.coeFn_add (T d) (U d),t d,v d] with s es et eu
  exact es.trans (congrArg₂ (· + ·) et eu)

theorem free_multiplier (i : Fin 3) {b : ℝ → ℝ} (c : Continuous b) (h : Decays b) :
    BoundedFormula (fun d s => (b s : ℂ) * d i s) := by
  obtain ⟨C,u⟩ := h 0
  simp only [iteratedDeriv_zero] at u
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (u 0 le_rfl)
  let f (s : ℝ) := Complex.ofReal (b (max s 0))
  have hf : Continuous f := Complex.continuous_ofReal.comp (c.comp (continuous_id.max continuous_const))
  have hb (s : ℝ) : ‖f s‖ ≤ C := by
    rw [show f s = Complex.ofReal _ from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact (u _ (le_max_right s 0)).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right s 0))))
  obtain ⟨T,_,e⟩ := Join.coeff f hf hC hb
  refine ⟨T.comp (pick i),fun d => ?_⟩
  filter_upwards [half_pos,e (d i)] with s hs he
  change T (d i) s = _
  rw [he,show f s = (b s : ℂ) by simp [f,hs.le]]

theorem free_column (h : Matching.Front a) :
    BoundedFormula (fun d s => (a.p s : ℂ) * (Complex.ofReal (-a.p 0) * tag d)) := by
  obtain ⟨_,e⟩ := h.p_decay
  obtain ⟨P,_,hP⟩ := weighted_compact (L := fun _ : ℝ => ContinuousLinearMap.id ℂ ℂ)
    continuous_const (fun _ => ContinuousLinearMap.norm_id_le.trans (by norm_num))
    a.smooth.2.1.continuous e
  exact ⟨P.comp (Complex.ofReal (-a.p 0) • tag),fun _ => hP _⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.free_multiplier
#print axioms LengthGrowth.TwoEnds.free_column
