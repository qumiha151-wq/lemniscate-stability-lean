import SolitonClassification.Remainders.SquareTransport

/-! # Continuation away from an arbitrary end and back from a stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

def forecast (d : Face) (y x : ℝ) :=
  (cos x:ℂ)*d.second y-(sin x:ℂ)*d.first y

theorem square_sub (Z W : ℂ) :
    ‖Z-W‖^2=‖Z‖^2+‖W‖^2-2*pairing Z W := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pairing,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem scaled_sub (Z W : ℂ) (u v : ℝ) :
    ‖(u:ℂ)*Z-(v:ℂ)*W‖^2=u^2*‖Z‖^2+v^2*‖W‖^2-2*u*v*pairing Z W := by
  rw [square_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,pair_real,pair_comm,
    pair_real,pair_comm W Z]
  ring

theorem predict (y x : ℝ) (a : 1≤‖d.first y‖)
    (b : pairing (d.second y) (d.first y)≤0) (i : x∈Icc 0 (π/2)) :
    x/2≤‖forecast d y x‖ ∧ cos x*‖d.second y‖≤‖forecast d y x‖ := by
  have v := half_sin i.1 i.2
  have c := quarter_cosine i
  have j : 0≤sin x := (div_nonneg i.1 (by norm_num)).trans v
  have m : cos x^2*‖d.second y‖^2+sin x^2≤‖forecast d y x‖^2 := by
    rw [forecast,scaled_sub]
    have k := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*cos x*sin x) b
    linarith only [k,mul_le_mul_of_nonneg_left (one_le_pow₀ a (n:=2)) (sq_nonneg (sin x))]
  constructor
  · apply v.trans
    apply (sq_le_sq₀ j (norm_nonneg _)).mp
    linarith only [m,show 0≤cos x^2*‖d.second y‖^2 by positivity]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow]
  linarith only [m,sq_nonneg (sin x)]

theorem cos_near (i : x∈Icc 0 (π/2)) (b : x≤1/4) : 1/2≤cos x := by
  have h := (show |sin x|≤|x| from abs_sin_le_abs)
  rw [abs_of_nonneg i.1] at h
  nlinarith only [quarter_cosine i,sin_sq_add_cos_sq x,pow_le_pow_left₀ (abs_nonneg _)
    (h.trans b) 2,sq_abs (sin x)]

end

/-! ## A strict lower bound prevents early loss -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Fitted
variable (h : Fitted d δ C L X)
include h

theorem forecast_error (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖forecast d y x-d.V x‖≤150000*C*δ := by
  rw [unrotate_V d x,forecast,sub_sub_sub_comm,←mul_sub,←mul_sub]
  obtain ⟨a,b⟩ := h.coarse_frame i j
  exact (norm_sub_le ..).trans ((add_le_add ((cos_bound ..).trans b)
    ((sin_bound ..).trans a)).trans_eq (by ring))

theorem away (i : x∈Icc L X) (j : y∈Icc L X) (a : 1≤‖d.first y‖)
    (b : pairing (d.second y) (d.first y)≤0)
    (m : 1000000*C*δ≤x ∨ 1000000*C*δ≤‖d.second y‖)
    (k : 1000000*C*δ≤1/4) : δ+x/16<d.r x := by
  obtain ⟨e,v⟩ := predict y x a b (h.range i)
  have p := norm_sub_norm_le (forecast d y x) (d.V x)
  rw [d.V_norm] at p
  have l := p.trans (h.forecast_error i j)
  have r := h.pos
  have u := le_mul_of_one_le_left r.le h.large
  rcases le_or_gt (1000000*C*δ) x with q|q
  · linarith only [u,l,r,e,q]
  have s := mul_le_mul_of_nonneg_right (cos_near (h.range i) (q.le.trans k))
    (norm_nonneg (d.second y))
  linarith only [u,l,s,r,v,q,m.resolve_left q.not_ge]
end Fitted

end

/-! ## Continuation in either direction -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

def clearance (d : Face) (δ x : ℝ) := d.r x-(δ+x/16)

theorem from_clearance (h : Regulated d δ C) (a : 0≤L) (b : X≤π/2) (u : L<X)
    (v : ∀ x∈Icc L X, 0≤clearance d δ x) : Fitted d δ C L X := by
  refine ⟨h,a,b,u,fun x j => ?_,fun x j => ?_⟩
  · linarith only [sub_nonneg.mp (v x j),a,j.1]
  linarith only [sub_nonneg.mp (v x j),h.pos]

theorem last_contact {f : ℝ → ℝ} (c : Continuous f)
    (a : ∃ y∈Icc s t, f y≤0) :
    ∃ x∈Icc s t, f x≤0 ∧ (x=t ∨ ∀ y∈Icc x t, 0≤f y) := by
  obtain ⟨y,i,j⟩ := a
  have k := first_low (s:=-t) (t:=-s) (c.comp continuous_neg)
    ⟨-y,⟨neg_le_neg i.2,neg_le_neg i.1⟩,show f (- -y)≤0 by simpa only [neg_neg]⟩
  obtain ⟨x,h,w,m⟩ := k
  refine ⟨-x,⟨le_neg.mp h.2,neg_le.mp h.1⟩,w,?_⟩
  rcases m with m|m
  · left;rw [←m,neg_neg]
  right
  intro u b
  have g : -u∈Icc (-t) x := ⟨neg_le_neg b.2,neg_le.mp b.1⟩
  simpa only [Function.comp_apply,neg_neg] using m (-u) g

end

/-! ## Complete intervals from both ends of the comparison -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem first_zero (d : Face) : d.first 0=d.U 0 := by simp [Face.first,fstAxis]
theorem second_zero (d : Face) : d.second 0=d.V 0 := by simp [Face.second,sndAxis]
theorem first_end (d : Face) : d.first (π/2)= -d.V (π/2) := by simp [Face.first,fstAxis]
theorem second_end (d : Face) : d.second (π/2)=d.U (π/2) := by simp [Face.second,sndAxis]

def gate (C δ : ℝ) := 1000000*C*δ

theorem clearance_c (d : Face) (δ : ℝ) : Continuous (clearance d δ) :=
  d.r_c.sub (continuous_const.add (continuous_id'.div_const _))

theorem rising_arc (h : Regulated d δ C) (k : gate C δ≤1/4)
    (u : 1≤‖d.U 0‖) (v : gate C δ≤d.r 0) (b : pairing (d.V 0) (d.U 0)≤0) :
    Fitted d δ C 0 (π/2) := by
  have r : 0<π/2 := by positivity
  have s : δ<gate C δ := by
    unfold gate
    linarith only [le_mul_of_one_le_left h.pos.le h.large,h.pos]
  apply from_clearance h le_rfl le_rfl r
  by_contra! w
  obtain ⟨t,j,l⟩ := w
  obtain ⟨x,i,a,g⟩ := first_low (clearance_c d δ) ⟨t,j,l.le⟩
  have e : 0<x := i.1.lt_of_ne (by
    intro m;subst x;unfold clearance at a;linarith only [a,s,v])
  have f := from_clearance h le_rfl i.2 e (g.resolve_left e.ne)
  rw [←first_zero] at u
  rw [←second_zero,←first_zero] at b
  rw [←d.V_norm,←second_zero] at v
  exact (f.away (right_mem_Icc.mpr e.le) (left_mem_Icc.mpr e.le) u b (.inr v) k).not_ge
    (sub_nonpos.mp a)

theorem falling_arc (h : Regulated d δ C) (k : gate C δ≤1/4)
    (v : d.r (π/2)=1) (b : pairing (d.U (π/2)) (-d.V (π/2))≤0) :
    Fitted d δ C (gate C δ) (π/2) := by
  have r : gate C δ<π/2 := by linarith only [pi_gt_three,k]
  have l := show 0<gate C δ by unfold gate;have := h.cp;have := h.pos;positivity
  have s : δ<gate C δ := by
    unfold gate
    linarith only [le_mul_of_one_le_left h.pos.le h.large,h.pos]
  apply from_clearance h l.le le_rfl r
  by_contra! w
  obtain ⟨t,j,q⟩ := w
  obtain ⟨x,i,a,g⟩ := last_contact (clearance_c d δ) ⟨t,j,q.le⟩
  have e : x<π/2 := i.2.lt_of_ne (by
    intro m;subst x;unfold clearance at a;linarith only [a,v,s,k,pi_lt_four])
  have f := from_clearance h (l.le.trans i.1) le_rfl e (g.resolve_left e.ne)
  have u : 1≤‖d.first (π/2)‖ := by rw [first_end,norm_neg,d.V_norm,v]
  rw [←second_end,←first_end] at b
  exact (f.away (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) u b (.inl i.1) k).not_ge
    (sub_nonpos.mp a)

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.scaled_sub
#print axioms ClosedSimilarity.Limits.Remainders.predict
#print axioms ClosedSimilarity.Limits.Remainders.cos_near
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.away
#print axioms ClosedSimilarity.Limits.Remainders.from_clearance
#print axioms ClosedSimilarity.Limits.Remainders.last_contact
#print axioms ClosedSimilarity.Limits.Remainders.rising_arc
#print axioms ClosedSimilarity.Limits.Remainders.falling_arc
