import SolitonClassification.Excess.StraightCost
import SolitonClassification.Spiral.InflectionCount

/-! # The cuts stay clear of low stress and their remaining travel is controlled -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

theorem mesh_stress (p : Profile) : mesh p^2*p.A^2=raise p := by
  have u := raise_pos p
  rw [mesh,←raise_cube]
  field_simp

theorem duration_positive (f : Stage p C) (i : e^2=1) : 0<duration p C i := by
  rw [f.duration_eq,← (f.side i).time_zero]
  exact (f.side i).time.strictMono f.angle_pos

theorem interior_stress (f : Stage p C) (i : e^2=1)
    (j : x ∈ Icc 0 (duration p C i)) : mesh p^2≤p.slow.w (e*x) := by
  let d := f.side i
  have h : d.time.symm x ∈ Icc 0 (stopAngle p C) := by
    rw [mem_Icc,d.time.le_symm_apply,d.time.symm_apply_le,d.time_zero]
    exact ⟨j.1,by rw [f.duration_eq] at j;exact j.2⟩
  have u : mesh p≤d.r (d.time.symm x) := (f.central i).active _ h
  have k := pow_le_pow_left₀ (mesh_pos p).le u 2
  rw [Dial.r_sq,OrderIso.apply_symm_apply] at k
  exact k.trans_eq (Peak.size p i _)

theorem span_height (f : Stage p C)
    (j : x ∈ Icc (-leftTime p C) (rightTime p C)) : raise p ≤ Radius.stress p.c (p.arcAt x) := by
  have u : mesh p^2≤p.slow.w x := by
    rcases le_total 0 x with k | k
    · simpa only [one_mul] using interior_stress f (e:=1) (by norm_num) ⟨k,j.2⟩
    · simpa using interior_stress f (x:= -x) (e:= -1) (by norm_num)
        ⟨neg_nonneg.mpr k,neg_le.mp j.1⟩
  rw [p.slow_size,le_div_iff₀ (sq_pos_of_pos p.Ap),mesh_stress] at u
  exact u

structure Cut (p : Profile) (C s : ℝ) : Prop where
  height : Radius.stress p.c s ≤ (43*C)^2*raise p
  distance : ‖p.X s‖≤p.A*D*(1+2500*C^3*mesh p^2)

theorem Narrow.cut (f : Narrow p C) (i : e^2=1) :
    Cut p C (p.arcAt (e*duration p C i)) := by
  have j := right_mem_Icc.mpr f.angle_pos.le
  have u := f.radius_close i j
  rw [f.stop_cos] at u
  have a := p.Ap
  have l := pow_le_pow_left₀ ((f.side i).r_nn _) (show (f.side i).r (stopAngle p C)≤
    43*C*mesh p by linarith only [(abs_le.mp u).2]) 2
  rw [f.cut_radius,p.slow_size,div_le_iff₀ (sq_pos_of_pos a),mul_pow (43*C),mul_assoc _ _ (p.A^2),
    mesh_stress] at l
  refine ⟨l,?_⟩
  have m := mul_le_mul_of_nonneg_left (f.cut_norm i) D_pos.le
  rw [f.radius_eq] at m
  change ‖p.X (p.arcAt _)/(p.A:ℂ)‖≤_ at m
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,div_le_iff₀ a] at m
  exact m.trans_eq (by ring)

end

/-! ## Disjointness from any low-stress center fixes the placement within a period -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

def mark (p : Profile) (y x : ℝ) : ℝ × ℂ :=
  (Radius.stress p.c (y+p.A*x),p.X (y+p.A*x))

theorem mark_periodic (p : Profile) : Function.Periodic (mark p) p.c.period := by
  intro y
  funext x
  have i : Function.Periodic p.X p.c.period := p.c.lowBendingCurve.curve_periodic
  unfold mark
  rw [add_right_comm y,i]
  unfold Radius.stress
  rw [p.c.periodic_k _,p.c.periodic_v _]

theorem Cut.move {y : ℝ} (h : Cut p C (p.arcAt x)) (k : mark p p.o=mark p y) :
    Cut p C (y+p.A*x) := by
  have g : Radius.stress p.c (p.arcAt x)=Radius.stress p.c (y+p.A*x) :=
    congrArg Prod.fst (congrFun k x)
  have a : p.X (p.arcAt x)=p.X (y+p.A*x) := congrArg Prod.snd (congrFun k x)
  exact ⟨g.ge.trans h.height,(congrArg norm a).ge.trans h.distance⟩

theorem Cut.disjoint (f : Stage p C) {y z : ℝ} (k : mark p p.o=mark p y)
    (h : Radius.stress p.c z<raise p) :
    z<y-p.A*leftTime p C ∨ y+p.A*rightTime p C<z := by
  by_contra! v
  have a := p.Ap
  let t := (z-y)/p.A
  have j : t ∈ Icc (-leftTime p C) (rightTime p C) := by
    rw [mem_Icc,show t=(z-y)/p.A by rfl,le_div_iff₀ a,div_le_iff₀ a]
    exact ⟨by linarith only [v.1],by linarith only [v.2]⟩
  have g : Radius.stress p.c (p.arcAt t)=Radius.stress p.c (y+p.A*t) :=
    congrArg Prod.fst (congrFun k t)
  rw [show t=(z-y)/p.A by rfl,mul_div_cancel₀ _ a.ne',add_sub_cancel] at g
  exact h.not_ge ((span_height f j).trans_eq g)

theorem Narrow.placement (f : Narrow p C) (h : Radius.stress p.c 0<raise p) :
    ∃ s t, 0<s ∧ t<p.c.period ∧ t-s=p.A*spanTime p C ∧ Cut p C s ∧ Cut p C t := by
  obtain ⟨y,i,k⟩ := (mark_periodic p).exists_mem_Ico p.c.period_pos p.o 0
  rw [zero_add] at i
  have e : Radius.stress p.c p.c.period<raise p := by
    have w : Radius.stress p.c (0+p.c.period)=Radius.stress p.c 0 := by
      unfold Radius.stress
      rw [p.c.periodic_k _,p.c.periodic_v _]
    rw [zero_add] at w;exact w.trans_lt h
  have a : 0<leftTime p C := duration_positive f.toStage _
  have b : 0<rightTime p C := duration_positive f.toStage _
  have j := (Cut.disjoint f.toStage k h).resolve_right (by
    linarith only [i.1,mul_pos p.Ap b])
  have l := (Cut.disjoint f.toStage k e).resolve_left (by
    linarith only [i.2,mul_pos p.Ap a])
  refine ⟨_,_,j,l,by unfold spanTime;ring,?_,?_⟩
  · simpa only [leftTime,neg_one_mul,mul_neg,←sub_eq_add_neg] using
      (f.cut (e:= -1) (by norm_num)).move k
  · simpa only [rightTime,one_mul] using (f.cut (e:=1) (by norm_num)).move k

end

/-! ## Low stress at a cut bounds the extra length beyond radial departure -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

variable {d : Family L A q K a b} {n : ℕ}
namespace Departure

variable (h : Trip L A q K a b n)

theorem center_low : Radius.stress h.profile.c 0≤A := by
  have i := Spiral.initial h.arc.b h.arc.c
  have a : h.arc.x.k 0=0 := i.1.inflection
  have b : h.arc.x.v 0=h.arc.c := i.2
  rw [h.stress_eq,stress,a,b,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0),
    zero_div,zero_add,norm_mul,norm_mul,Complex.norm_I,dir_norm,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact h.arc.slope

theorem mirror_cut (j : Cut h.profile C s) :
    Cut h.profile C (h.profile.c.period-s) := by
  have k := h.half.finish.symmetry s
  rw [h.period]
  refine ⟨by rw [h.stress_eq,h.mirror,←h.stress_eq];exact j.height,?_⟩
  have e : ‖vec h.arc.x (2*h.duration-s)‖=‖vec h.arc.x s‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_vec_sq,norm_vec_sq,Trip.duration,k.2.2.1,k.2.2.2,neg_sq,neg_sq]
  rw [h.position,e,←h.position]
  exact j.distance

theorem travel_estimate (v : 0<B) (k : Corridor h.arc B Ray.rightTime)
    (i : s≤h.duration) :
    s-h.arc.R^3≤B*Radius.stress h.profile.c s/h.arc.R^3 := by
  have r := h.arc.pos
  rcases le_total s (h.arc.R^3) with m|m
  · rw [h.stress_eq]
    exact (sub_nonpos.mpr m).trans (by positivity)
  obtain ⟨t,j,rfl⟩ := h.return_time ⟨m,i⟩
  have y := k.lower j
  rw [Arc.motionW,Arc.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r] at y
  have a : t≤B*(‖stress h.arc.x (h.arc.R^3*(1+t))‖/h.arc.R^6) :=
    (le_add_of_nonneg_left h.arc.slow_pos.le).trans y
  rw [h.stress_eq,Arc.time]
  field_simp at a ⊢
  linarith only [a]

theorem radial_extension (v : 0<B) (k : Corridor h.arc B Ray.rightTime) (i : s≤h.duration) :
    s-‖h.profile.X s‖≤deficit h.arc (h.arc.R^3)+
      2*(B*Radius.stress h.profile.c s/h.arc.R^3) := by
  have t := (abs_norm_sub_norm_le _ _).trans (h.arc.vec_lip (h.arc.R^3) s)
  have l := (abs_le.mp t).2
  rw [h.position]
  unfold deficit
  rcases le_total s (h.arc.R^3) with j|j
  · rw [abs_of_nonneg (sub_nonneg.mpr j)] at l
    have a := h.arc.pos
    have b : 0≤B*Radius.stress h.profile.c s/h.arc.R^3 := by rw [h.stress_eq];positivity
    linarith only [l,b]
  rw [abs_of_nonpos (sub_nonpos.mpr j)] at l
  linarith only [l,travel_estimate h v k i]

end Departure

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.span_height
#print axioms ClosedSimilarity.Limits.Excess.Narrow.cut
#print axioms ClosedSimilarity.Limits.Excess.Narrow.placement
#print axioms ClosedSimilarity.Limits.Excess.Departure.radial_extension
#print axioms ClosedSimilarity.Limits.Excess.Departure.center_low
#print axioms ClosedSimilarity.Limits.Excess.Departure.mirror_cut
