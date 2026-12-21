import LengthGrowth.TwoEnds.GridSpeed

/-! # Regularity of the cosine test and its transported flux -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Grid
variable {ξ ε z : ℝ}

namespace Panel
variable (P : Panel) (F : Frame)

theorem Good.space_cont (h : P.Good) (k : F.Good) :
    Continuous (Function.uncurry (P.Z F)) ∧ Continuous (Function.uncurry (P.Zu F)) ∧
    Continuous (Function.uncurry (P.Zt F)) ∧ Continuous (Function.uncurry (P.Ztu F)) := by
  have s := h.stretch.c.comp (continuous_fst (Y := ℝ))
  have b := h.slide.c.comp (continuous_fst (Y := ℝ))
  have r := h.slide.r.comp (continuous_fst (Y := ℝ))
  have v := k.size.c.comp (continuous_fst (Y := ℝ))
  have j := k.size.r.comp (continuous_fst (Y := ℝ))
  have g := k.shift.c.comp (continuous_fst (Y := ℝ))
  have m := k.shift.r.comp (continuous_fst (Y := ℝ))
  have c := χ_smooth.continuous.comp (continuous_snd (X := ℝ))
  have d := (χ_smooth.continuous_deriv (by simp)).comp (continuous_snd (X := ℝ))
  have a : Continuous (Function.uncurry P.X) :=
    (s.mul continuous_snd).add (b.mul (continuous_const.sub c))
  have e : Continuous (Function.uncurry P.J) := s.sub (b.mul d)
  have p : Continuous (Function.uncurry P.Y) :=
    (continuous_const.mul continuous_snd).add (r.mul (continuous_const.sub c))
  have q : Continuous (Function.uncurry P.I) := continuous_const.sub (r.mul d)
  have z : Continuous (Function.uncurry (P.Z F)) :=
    (g.add (continuous_const.mul a)).div v (fun y => (k.positive y.1).ne')
  have u : Continuous (Function.uncurry (P.Zu F)) :=
    (continuous_const.mul e).div v (fun y => (k.positive y.1).ne')
  exact ⟨z,u,((m.add (continuous_const.mul p)).sub (z.mul j)).div v
    (fun y => (k.positive y.1).ne'),((continuous_const.mul q).sub (u.mul j)).div v
    (fun y => (k.positive y.1).ne')⟩

theorem Good.smooth (h : P.Good) (k : F.Good) (ξ : ℝ)
    (y : ℝ × ℝ) (hy : 0 < y.1) : ContDiffAt ℝ 1 (Function.uncurry (P.weight F ξ)) y := by
  have s := (h.stretch.smooth hy).comp y contDiffAt_fst
  have b := (h.slide.smooth hy).comp y contDiffAt_fst
  have v := (k.size.smooth hy).comp y contDiffAt_fst
  have g := (k.shift.smooth hy).comp y contDiffAt_fst
  have c := ((contDiff_infty.mp χ_smooth 1).contDiffAt).comp y contDiffAt_snd
  have d := ((contDiff_infty.mp (contDiff_infty_iff_deriv.mp χ_smooth).2 1).contDiffAt).comp y
    contDiffAt_snd
  have a : ContDiffAt ℝ 1 (Function.uncurry P.X) y :=
    (s.mul contDiffAt_snd).add (b.mul (contDiffAt_const.sub c))
  have e : ContDiffAt ℝ 1 (Function.uncurry P.J) y := s.sub (b.mul d)
  have z : ContDiffAt ℝ 1 (Function.uncurry (P.Z F)) y :=
    (g.add (contDiffAt_const.mul a)).div v (k.positive y.1).ne'
  have u : ContDiffAt ℝ 1 (Function.uncurry (P.Zu F)) y :=
    (contDiffAt_const.mul e).div v (k.positive y.1).ne'
  exact u.mul (contDiffAt_const.mul z).cos

theorem Good.cosine (h : P.Good) (k : F.Good) (ξ : ℝ) :
    Weak.Weight (P.weight F ξ) (P.variation F ξ) := by
  obtain ⟨z,u,v,w⟩ := h.space_cont P F k
  have j := continuous_const (y := ξ) |>.mul z
  exact ⟨u.mul (Real.continuous_cos.comp j),(w.mul (Real.continuous_cos.comp j)).sub (((continuous_const.mul v).mul u).mul (Real.continuous_sin.comp j)),
    h.smooth P F k ξ,fun _ ht => h.weight_time P F k ξ ht⟩

end Panel
end Grid
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.Good.cosine
