import PhaseHullFlow.RadiusConstants

/-! # Local averages of angular lifts with endpoint cutoff -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def tent (P h x y : ℝ) := min (min y (P-y)) (max 0 (h-|y-x|))
def massAt (P h x : ℝ) := ∫ y in 0..P,tent P h x y
def average (P h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (∫ y in 0..P,tent P h x y*f y)/massAt P h x

theorem min_close (i : |a-b|≤d) (j : |c-k|≤d) : |min a c-min b k|≤d := by
  rw [abs_le] at *
  constructor
  · have h : min b k-d ≤ min a c := le_min
      (by linarith only [i.1,min_le_left b k]) (by linarith only [j.1,min_le_right b k])
    linarith only [h]
  · have h : min a c-d ≤ min b k := le_min
      (by linarith only [i.2,min_le_left a c]) (by linarith only [j.2,min_le_right a c])
    linarith only [h]

theorem ramp (i : |a-b|≤d) : |max 0 (h-|a|)-max 0 (h-|b|)|≤d := by
  have j := (abs_abs_sub_abs_le_abs_sub a b).trans i
  have v := min_close (a:=0) (b:=0)
    (by rw [sub_zero,abs_zero];exact (abs_nonneg _).trans i)
    (show |(|a|-h)-(|b|-h)|≤d by rwa [sub_sub_sub_cancel_right])
  have r (t : ℝ) : max (-0) (-t) = -min 0 t := by
    rcases le_total 0 t with w|w
    · rw [min_eq_left w,max_eq_left (neg_le_neg w)]
    rw [min_eq_right w,max_eq_right (neg_le_neg w)]
  rw [show h-|a|=-(|a|-h) by ring,show h-|b|=-(|b|-h) by ring,
    ←neg_zero (G:=ℝ),r,r,neg_sub_neg,abs_sub_comm]
  exact v

theorem tent_lip (P h x : ℝ) : LipschitzWith 1 (tent P h x) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,tent]
  refine min_close (min_close le_rfl ?_) (ramp ?_)
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
  rw [sub_sub_sub_cancel_right]

theorem tent_shift (P h x y t : ℝ) : |tent P h x t-tent P h y t|≤|x-y| := by
  refine min_close (by rw [sub_self,abs_zero];positivity) (ramp ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem tent_nn (h x : ℝ) (i : t∈Icc 0 P) : 0≤tent P h x t :=
  le_min (le_min i.1 (sub_nonneg.mpr i.2)) (le_max_left _ _)
end Angular

end

/-! ## A uniform positive denominator for local averages -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem massAt_pos (p : 0<P) (e : 0<h) (i : x∈Icc 0 P) : 0<massAt P h x := by
  refine intervalIntegral.integral_pos p (tent_lip _ _ _).continuous.continuousOn
    (fun _ j => tent_nn _ _ (Ioc_subset_Icc_self j)) ?_
  let a := max 0 (x-h)
  let b := min P (x+h)
  have l : a<b := by
    unfold a b
    exact max_lt (lt_min p (by linarith only [e,i.1]))
      (lt_min (by linarith only [e,i.2]) (by linarith only [e]))
  obtain ⟨y,u,w⟩ := exists_between l
  obtain ⟨j,k⟩ := max_lt_iff.mp u
  obtain ⟨v,s⟩ := lt_min_iff.mp w
  have d : |y-x|<h := by rw [abs_lt];constructor <;> linarith only [k,s]
  exact ⟨y,⟨j.le,v.le⟩,lt_min (lt_min j (sub_pos.mpr v))
    ((sub_pos.mpr d).trans_le (le_max_right _ _))⟩

theorem cutoff (p : 0<P) (e : 0<h) :
    ∃ r>0,∀ x∈Icc (0:ℝ) P,r≤massAt P h x := by
  have ct : Continuous (massAt P h) := by
    have i : LipschitzWith ⟨P,p.le⟩ (massAt P h) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq,massAt,massAt,←intervalIntegral.integral_sub
        ((tent_lip _ _ _).continuous.intervalIntegrable _ _) ((tent_lip _ _ _).continuous.intervalIntegrable _ _)]
      have t := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=P)
        (f:=fun t => tent P h x t-tent P h y t) (C:=|x-y|) fun t _ =>
          by rw [Real.norm_eq_abs];exact tent_shift _ _ _ _ _
      rw [Real.norm_eq_abs,sub_zero,abs_of_pos p,mul_comm] at t
      exact t
    exact i.continuous
  obtain ⟨x,i,v⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr p.le) ct.continuousOn
  exact ⟨_,massAt_pos p e i,fun _ j => v j⟩
end Angular

end

/-! ## Averages and their spatial approximation error -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem tent_int (v : AC2 P f) (h x : ℝ) :
    IntervalIntegrable (fun t => tent P h x t*f t) volume 0 P :=
  ((tent_lip _ _ _).continuous.continuousOn.mul v.cont).intervalIntegrable

theorem mean_diff (p : 0<P) (e : 0<h) (i : x∈Icc 0 P) (v : AC2 P f) (b : ℝ) :
    (average P h f x-b)*massAt P h x = ∫ t in 0..P,tent P h x t*(f t-b) := by
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (tent_int v h x)
    (((tent_lip _ _ _).continuous.intervalIntegrable _ _).mul_const _),
    intervalIntegral.integral_mul_const,average,sub_mul,div_mul_cancel₀ _ (massAt_pos p e i).ne',mul_comm b]
  rfl

theorem mean_close (p : 0<P) (e : 0<h) (i : x∈Icc 0 P) (v : AC2 P f)
    (w : Osc P h L f) : |average P h f x-f x|≤L := by
  have r := massAt_pos p e i
  have a : IntervalIntegrable (fun t => tent P h x t*(f t-f x)) volume 0 P :=
    ((tent_lip _ _ _).continuous.continuousOn.mul (v.cont.sub continuousOn_const)).intervalIntegrable
  apply le_of_mul_le_mul_right _ r
  rw [←show |(average P h f x-f x)*massAt P h x|=|average P h f x-f x| *massAt P h x by rw [abs_mul,abs_of_pos r],mean_diff p e i v,mul_comm L,massAt,
    ←intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs p.le).trans
    (intervalIntegral.integral_mono_on p.le a.abs
      (((tent_lip _ _ _).continuous.intervalIntegrable _ _).mul_const _) ?_)
  intro t j
  rw [abs_mul,abs_of_nonneg (tent_nn h x j)]
  by_cases l : |t-x|≤2*h
  · exact mul_le_mul_of_nonneg_left (w t j x i l) (tent_nn h x j)
  have q : tent P h x t=0 := le_antisymm ((min_le_right _ _).trans
    (max_le le_rfl (by linarith only [l,e]))) (tent_nn h x j)
  rw [q,zero_mul,zero_mul]
end Angular

end

/-! ## Control of spatial derivatives using the initial variation -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem variation_range (a : AC2 P f) (k : variation P f≤K)
    (i : x∈Icc 0 P) (j : y∈Icc 0 P) : |f x-f y|≤K := by
  rcases le_total y x with w|w
  · exact (ordered_osc a.1 j i w).trans k
  rw [abs_sub_comm]
  exact (ordered_osc a.1 i j w).trans k

theorem mean_lip (p : 0<P) (e : 0<h) (u : 0<r) (b : ∀ x∈Icc (0:ℝ) P,r≤massAt P h x)
    (v : AC2 P f) (k : variation P f≤K) (w : Osc P h L f)
    (i : x∈Icc 0 P) (j : y∈Icc 0 P) :
    |average P h f x-average P h f y|≤((K+L)*P/r)*|x-y| := by
  let d := average P h f y
  have t (z) : IntervalIntegrable (fun a => tent P h z a*(f a-d)) volume 0 P :=
    ((tent_lip _ _ _).continuous.continuousOn.mul (v.cont.sub continuousOn_const)).intervalIntegrable
  have a := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=P)
    (f:=fun s => tent P h x s*(f s-d)-tent P h y s*(f s-d)) (C:=|x-y| *(K+L)) (by
      intro s q
      have m : s∈Icc 0 P := by simpa only [uIcc_of_le p.le] using uIoc_subset_uIcc q
      rw [Real.norm_eq_abs,←sub_mul,abs_mul]
      apply mul_le_mul (tent_shift _ _ _ _ _) _ (abs_nonneg _) (abs_nonneg _)
      have l := mean_close p e j v w
      rw [abs_sub_comm] at l
      exact (abs_sub_le (f s) (f y) d).trans (add_le_add (variation_range v k m j) l))
  rw [intervalIntegral.integral_sub (t x) (t y),←mean_diff p e i v,
    ←mean_diff p e j v,show average P h f y-d=0 by simp [d],zero_mul,sub_zero,
    Real.norm_eq_abs,abs_mul,abs_of_pos (massAt_pos p e i),sub_zero,abs_of_pos p] at a
  apply le_of_mul_le_mul_right _ u
  refine (mul_le_mul_of_nonneg_left (b x i) (abs_nonneg _)).trans (a.trans_eq ?_)
  field_simp
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.tent_lip
#print axioms MigrationGeometry.PhaseHulls.Angular.cutoff
#print axioms MigrationGeometry.PhaseHulls.Angular.mean_close
#print axioms MigrationGeometry.PhaseHulls.Angular.mean_lip
