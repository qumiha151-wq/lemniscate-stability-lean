import SolitonClassification.NearMinimum.RadialFluxLoss

/-! # Transverse cancellation and cut placement across the mirror -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}
open Excess

theorem pair_near {p : Profile} (h : Narrow p C) :
    ‖p.X (p.arcAt (-Excess.leftTime p C))+p.X (p.arcAt (Excess.rightTime p C))‖≤
      94*D*C*p.A*Excess.mesh p := by
  have e : (1:ℝ)^2=1 := by norm_num
  have i : (-1:ℝ)^2=1 := by norm_num
  have a := (norm_sub_le _ _).trans (add_le_add (h.cut_near e) (h.cut_near i))
  rw [sub_sub_sub_cancel_right] at a
  have b := mul_le_mul_of_nonneg_left a D_pos.le
  have d : ‖(D:ℂ)‖=D := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]
  rw [←d,←norm_mul,mul_sub,h.cut_eq,h.cut_eq,Complex.ofReal_neg,Complex.ofReal_one,
    one_mul,one_mul,neg_one_mul,neg_one_mul,neg_mul,sub_neg_eq_add,←add_mul,
    norm_mul,Peak.base_norm,mul_one,add_comm (p.slow.Y _),d] at b
  change ‖p.X _/(p.A:ℂ)+p.X _/(p.A:ℂ)‖≤_ at b
  rw [←add_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.Ap,div_le_iff₀ p.Ap] at b
  exact b.trans_eq (by ring)

end Pure

end

/-! ## Position control survives translation to a single period -/

section
namespace Pure
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}
open Excess
variable {p : Profile}

theorem paired_place (f : Narrow p C) (h : Radius.stress p.c 0<raise p) :
    ∃ s t, 0<s ∧ t<p.c.period ∧ t-s=p.A*spanTime p C ∧ Cut p C s ∧ Cut p C t ∧
      ‖p.X s+p.X t‖≤94*D*C*p.A*Excess.mesh p := by
  obtain ⟨y,i,k⟩ := (mark_periodic p).exists_mem_Ico p.c.period_pos p.o 0
  rw [zero_add] at i
  have e : Radius.stress p.c p.c.period<raise p := by
    have w : Radius.stress p.c (0+p.c.period)=Radius.stress p.c 0 := by
      unfold Radius.stress
      rw [p.c.periodic_k _,p.c.periodic_v _]
    rw [zero_add] at w;exact w.trans_lt h
  have a : 0<Excess.leftTime p C := duration_positive f.toStage _
  have b : 0<Excess.rightTime p C := duration_positive f.toStage _
  have j := (Cut.disjoint f.toStage k h).resolve_right (by
    linarith only [i.1,mul_pos p.Ap b])
  have l := (Cut.disjoint f.toStage k e).resolve_left (by
    linarith only [i.2,mul_pos p.Ap a])
  refine ⟨_,_,j,l,by unfold spanTime;ring,?_,?_,?_⟩
  · simpa only [Excess.leftTime,neg_one_mul,mul_neg,←sub_eq_add_neg] using
      (f.cut (e:= -1) (by norm_num)).move k
  · simpa only [Excess.rightTime,one_mul] using (f.cut (e:=1) (by norm_num)).move k
  · have l₁ : p.X (p.arcAt (-Excess.leftTime p C))=p.X (y-p.A*Excess.leftTime p C) := by
      rw [sub_eq_add_neg,←mul_neg]
      exact congrArg Prod.snd (congrFun k _)
    have l₂ : p.X (p.arcAt (Excess.rightTime p C))=p.X (y+p.A*Excess.rightTime p C) :=
      congrArg Prod.snd (congrFun k _)
    rw [←l₁,←l₂]
    exact pair_near f

end Pure

end

/-! ## Linear growth of stress up to the terminal face -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

def Control (z : Run L q c) (B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 Ray.rightTime, t ≤ B*‖z.motion.W t‖

theorem family_control (d : BranchFamily L q c) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop, Control (d.p n).z B := by
  have a := (d.p 0).z.passage.width.pos
  have h := (lt_div_iff₀ γ_pos).mp right_end
  let e := (2-Ray.rightTime*γ)/6
  have r : 0<e := by unfold e;linarith only [h]
  let u := min e (c/2)
  have l : 0<u := lt_min r (by positivity)
  refine ⟨u⁻¹,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp d.return_norm _
    (show 0<e*(c/4) by positivity)] with n i
  intro t j
  rw [←div_eq_inv_mul,le_div_iff₀ l,mul_comm]
  rcases le_total t (c/4) with g|g
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) j.1).trans
      ((d.p n).z.lower ⟨j.1,g⟩)
  have w := i t ⟨j.1,j.2.trans right_end.le⟩
  rw [Real.dist_eq,Motion.w] at w
  have k : 2*e*t≤waveHeight t := by
    unfold e waveHeight
    linarith only [mul_le_mul_of_nonneg_right j.2 (mul_nonneg γ_pos.le j.1)]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) j.1).trans
    (by linarith only [k,mul_le_mul_of_nonneg_left g r.le,(abs_lt.mp w).2])

end Pure

end

/-! ## Arclength on the slow arc from local stress -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

theorem travel (v : 0<B) (k : Control p.z B) (i : s≤p.half) :
    s-p.z.R^3≤B*‖p.z.x.S s‖/p.z.R^3 := by
  have r := p.z.pos
  rcases le_total s (p.z.R^3) with m|m
  · exact (sub_nonpos.mpr m).trans (by positivity)
  let t := s/p.z.R^3-1
  have j : t ∈ Icc 0 Ray.rightTime := by
    unfold half Run.time at i
    unfold t
    rw [mem_Icc,sub_nonneg,le_div_iff₀ (by positivity),one_mul,sub_le_iff_le_add,
      div_le_iff₀ (by positivity)]
    exact ⟨m,by linarith only [i,mul_le_mul_of_nonneg_left p.times.2 (pow_pos r 3).le]⟩
  have a := k t j
  rw [Run.motionW,Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,
    show p.z.R^3*(1+t)=s by unfold t;field_simp;ring] at a
  unfold t at a
  field_simp at a ⊢
  linarith only [a]

end Branch
end Pure

end

/-! ## Reflection reduces both cuts to the first half-period -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

theorem position (s : ℝ) : p.profile.X s=p.z.x.X s :=
  Complex.re_add_im _

theorem stress (s : ℝ) : Radius.stress p.profile.c s=‖p.z.x.S s‖ := p.curve_stress s

theorem mirror_cut (j : Cut p.profile C s) :
    Cut p.profile C (p.length-s) := by
  have k := p.mirror s
  refine ⟨?_,?_⟩
  · rw [p.stress,k.2.2,Complex.norm_conj,←p.stress]
    exact j.height
  rw [p.position,k.2.1,norm_neg,Complex.norm_conj,←p.position]
  exact j.distance

theorem center_low : Radius.stress p.profile.c 0≤ initialCost L := by
  have a : 0<L := by linarith only [p.z.passage.mark.start]
  rw [p.stress]
  exact p.z.origin_stress ⟨le_rfl,by positivity⟩

theorem paired (l : initialCost L<raise p.profile) (h : Narrow p.profile C)
    (b : p.profile.length<2*spanTime p.profile C) :
    ∃ s t, s∈Icc 0 p.half ∧ t∈Icc 0 p.half ∧ Cut p.profile C s ∧ Cut p.profile C t ∧
      s+t=p.length-p.profile.A*spanTime p.profile C ∧
      |(p.z.x.X s).im+(p.z.x.X t).im|≤94*D*C*p.profile.A*Excess.mesh p.profile := by
  obtain ⟨s,t,i,o,r,z,w,f⟩ := paired_place h (p.center_low.trans_lt l)
  have a := p.profile.Ap
  rw [Profile.length,div_lt_iff₀ a] at b
  change p.length<_ at b
  change t<p.length at o
  refine ⟨s,p.length-t,⟨i.le,?_⟩,⟨(sub_pos.mpr o).le,?_⟩,z,p.mirror_cut w,?_,?_⟩
  · unfold length at o b
    linarith only [r,o,b]
  · unfold length at b ⊢
    linarith only [r,i,b]
  · linarith only [r]
  rw [p.position,p.position] at f
  rw [(p.mirror t).2.1,Complex.neg_im,Complex.conj_im,neg_neg,←Complex.add_im]
  exact (Complex.abs_im_le_norm _).trans f

end Branch
end Pure

end

/-! ## Control of the excess travel past the radial point -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Excess
variable {J M : ℝ}

def extra (C B J : ℝ) := B*(43*C)^2*J

theorem beyond (v : 0<B) (k : Control p.z B) (u : p.profile.A≤J*p.z.R^3)
    (i : s≤p.half) (h : Cut p.profile C s) :
    s-p.z.R^3≤extra C B J*(p.profile.A*Excess.mesh p.profile^2) := by
  have r := p.z.pos
  have a := mul_le_mul_of_nonneg_left (Departure.stress_scale r u) (sq_nonneg (43*C))
  rw [←mul_div_assoc] at a
  have b := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right h.height (pow_nonneg r.le 3)).trans a) v.le
  rw [←mul_div_assoc,p.stress] at b
  exact (p.travel v k i).trans (b.trans_eq (by unfold extra;ring))

theorem radial_extension (i : s-p.z.R^3≤U) (j : 0≤U) :
    s-‖p.z.x.X s‖≤p.z.R^3-‖p.z.x.X (p.z.R^3)‖+2*U := by
  rcases le_total s (p.z.R^3) with h|h
  · have a := (abs_norm_sub_norm_le _ _).trans (p.z.x.unit_speed h)
    linarith only [(abs_le.mp a).2,j]
  have a := (abs_norm_sub_norm_le _ _).trans (p.z.x.unit_speed h)
  linarith only [(abs_le.mp a).1,i]

end Branch
end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.pair_near
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.paired_place
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.family_control
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.travel
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.paired
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.beyond
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.radial_extension
