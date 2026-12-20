import SolitonClassification.Mirror.SupportActions

/-! # A physical point is a mirror mark exactly under the pure dilation and normal conditions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem even_of_normal {p : Profile} {s : ℝ} (b : p.b=0) (h : NormalMark p s) :
    EvenAt p.c.k s := by
  have t := scene_base p s
  have u := scene_data p s (show Sign (-1) from .inr rfl) (show Sign 1 from .inl rfl)
  rw [b] at t
  rw [b,mul_zero] at u
  have e : sceneData p s (-1) 1 0=sceneData p s 1 1 0 := by simp [sceneData,h.1,h.2]
  intro x
  have y := congrArg (fun z : QuadState => z.1.1) (u.unique t e x)
  simpa only [sceneData,one_mul,neg_one_mul,sub_eq_add_neg] using y

theorem normal_iff (p : Profile) (s : ℝ) :
    MirrorPoint p.X s ↔ p.b=0 ∧ NormalMark p s := by
  rw [mirror_iff_even]
  exact ⟨fun e => ⟨(pure_at e).1,normal_mark e⟩,fun e => even_of_normal e.1 e.2⟩

open ShapeMoments.Shooting

theorem match_normal {p q : Profile} {s t η : ℝ}
    (b : p.b=0) (c : q.b=0) (u : NormalMark p s) (v : NormalMark q t)
    (h : Sign η) (m : q.c.k t=η*p.c.k s)
    (n : q.c.normalSupport t=η*p.c.normalSupport s) :
    Related (range p.X) (range q.X) := by
  have w := scene_data p s (show Sign 1 from .inl rfl) h
  have z := scene_base q t
  have x := (pure_at (even_of_normal b u)).2
  have y := (pure_at (even_of_normal c v)).2
  rw [x,b,mul_zero] at w
  rw [y,c] at z
  have e : sceneData q t 1 1 0=sceneData p s 1 η 0 := by
    simp [sceneData,u.1,u.2,v.1,v.2,m,n]
  have k (l : ℝ) : q.c.k l=η*p.c.k (s-t+1*l) := by
    have i := congrArg (fun a : QuadState => a.1.1) (z.unique w e (l-t))
    simp only [sceneData,one_mul,add_sub_cancel] at i
    rw [i,one_mul];congr 2;ring
  apply (Images.rates p q).mpr
  rcases h with rfl|rfl
  · exact ⟨false,s-t,1,one_ne_zero,fun l => by rw [one_mul];exact k l⟩
  exact ⟨true,s-t,1,one_ne_zero,fun l => by rw [one_mul];exact k l⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.normal_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.match_normal
