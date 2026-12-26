import LengthGrowth.LongChords.VariationalChords

/-! # Coherent arcs with disjoint interiors on the intrinsic circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

theorem unit_curve (Y : ClosedFrenetCurve) : LipschitzWith 1 Y.curve := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (Y.curve_deriv x).differentiableAt)
  intro s
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,(Y.curve_deriv s).deriv,NNReal.coe_one,Y.tangent_unit]

theorem end_error (Y : ClosedFrenetCurve) (v : 0<d) (x : ℝ) :
    ‖(∫ s in x..x+d,Y.curve s)-d • Y.curve x‖≤d^2 := by
  have j : (∫ s in x..x+d,Y.curve x)=d • Y.curve x := by
    rw [intervalIntegral.integral_const,add_sub_cancel_left]
  rw [←j,←intervalIntegral.integral_sub ((unit_curve Y).continuous.intervalIntegrable _ _)
    intervalIntegrable_const]
  have b : ∀ s ∈ uIoc x (x+d),‖Y.curve s-Y.curve x‖≤d := by
    rw [uIoc_of_le (le_add_of_nonneg_right v.le)]
    intro s e
    have k := (unit_curve Y).dist_le_mul s x
    rw [dist_eq_norm,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_pos (sub_pos.mpr e.1)] at k
    linarith only [k,e.2]
  simpa only [add_sub_cancel_left,abs_of_pos v,sq] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun s => Y.curve s-Y.curve x) b

theorem telescope (Y : ClosedFrenetCurve) (x y d : ℝ) :
    (∫ s in x..y,Y.curve (s+d)-Y.curve s)=
      (∫ s in y..y+d,Y.curve s)-(∫ s in x..x+d,Y.curve s) := by
  have c := (unit_curve Y).continuous
  have i := c.intervalIntegrable (μ:=volume)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (i _ _),
    intervalIntegral.integral_comp_add_right]
  have a := intervalIntegral.integral_add_adjacent_intervals (i x y) (i y (y+d))
  have b := intervalIntegral.integral_add_adjacent_intervals (i x (x+d)) (i (x+d) (y+d))
  linear_combination (norm:=abel) b-a

def chordRatio (Y : ClosedFrenetCurve) (d s : ℝ) :=
  ‖Y.curve (s+d)-Y.curve s‖/d

theorem arc_chord (Y : ClosedFrenetCurve) (v : 0<d) (j : x≤y) :
    ‖Y.curve y-Y.curve x‖≤ 2*d+(∫ s in x..y,chordRatio Y d s) := by
  let f s := ∫ t in s..s+d,Y.curve t
  let g s := d • Y.curve s
  have b : ‖g y-g x‖≤‖f y-f x‖+2*d^2 := by
    have l : g y-g x=(f y-f x)-(f y-g y)+(f x-g x) := by abel
    rw [l]
    apply (norm_add_le _ _).trans
    linarith only [norm_sub_le (f y-f x) (f y-g y),show ‖f y-g y‖≤d^2 from end_error Y v y,
      show ‖f x-g x‖≤d^2 from end_error Y v x]
  have i := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun s => Y.curve (s+d)-Y.curve s) j
  rw [telescope] at i
  unfold f g at b
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos v] at b
  unfold chordRatio
  rw [intervalIntegral.integral_div,←sub_le_iff_le_add',le_div_iff₀ v]
  linarith only [b,i]

end Variation

end

/-! ## Summing integrals over disjoint lifted arcs -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}
variable {ι : Type*} {S : Finset ι} {A B : ι → ℝ}

theorem interval_sum (cf : Continuous f) (n : ∀ t, 0≤f t) (i : x≤y)
    (l : ∀ a∈S,x≤A a ∧ A a<B a ∧ B a≤y)
    (j : ∀ a∈S,∀ b∈S,a≠b → B a≤A b ∨ B b≤A a) :
    (∑ a∈S,∫ s in A a..B a,f s)≤∫ s in x..y,f s := by
  classical
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with m|m
    · rw [m,Finset.sum_empty]
      exact intervalIntegral.integral_nonneg i (fun _ _ => n _)
    obtain ⟨a,g,t⟩ := S.exists_max_image A m
    have e := l a g
    have h (b) (z : b∈S.erase a) : x≤A b ∧ A b<B b ∧ B b≤A a := by
      obtain ⟨p,r⟩ := Finset.mem_erase.mp z
      exact ⟨(l b r).1,(l b r).2.1,(j b r a g p).resolve_right
        (not_le.mpr ((t b r).trans_lt e.2.1))⟩
    have q := ih (S.erase a) (Finset.erase_ssubset g) e.1 h
      (fun c u d v => j c (Finset.erase_subset _ _ u) d (Finset.erase_subset _ _ v))
    have d := cf.intervalIntegrable (μ:=volume)
    rw [←Finset.sum_erase_add _ _ g,←intervalIntegral.integral_add_adjacent_intervals
      (d x (A a)) (d (A a) y)]
    exact add_le_add q (intervalIntegral.integral_mono_interval le_rfl e.2.1.le e.2.2
      (Eventually.of_forall n) (d _ _))

structure Arcs (S : Finset ι) (A B : ι → ℝ) (p : ℝ) : Prop where
  span : ∀ i∈S,A i<B i ∧ B i-A i≤p
  separate : ∀ i∈S,∀ j∈S,i≠j → ∀ n m : ℤ,
    B i-n • p≤A j-m • p ∨ B j-m • p≤A i-n • p

theorem Arcs.sum (e : Arcs S A B p) (v : 0<p) (cf : Continuous f)
    (n : ∀ t,0≤f t) (pf : Function.Periodic f p) :
    (∑ a∈S,∫ t in A a..B a,f t)≤∫ t in 0..p,f t := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.sum_empty]
    exact intervalIntegral.integral_nonneg v.le (fun _ _ => n _)
  obtain ⟨k,r⟩ := h
  let x := A k
  have y (a : ι) := existsUnique_sub_zsmul_mem_Ico v (A a) x
  choose m hm using (fun a => (y a).exists)
  let a (i : ι) := A i-m i • p
  let b (i : ι) := B i-m i • p
  have l (i : ι) (z : i ∈ S) : x≤a i ∧ a i<b i ∧ b i≤x+p := by
    refine ⟨(hm i).1,sub_lt_sub_right (e.span i z).1 _,?_⟩
    by_cases c : i=k
    · subst i
      have w : m k=0 := (y k).unique (hm k) (by
        simp only [zero_smul,sub_zero,x,mem_Ico]
        exact ⟨le_rfl,lt_add_of_pos_right _ v⟩)
      rw [show b k=B k by simp [b,w]]
      unfold x
      linarith only [(e.span k r).2]
    have u := e.separate i z k r c (m i) (-1)
    simp only [neg_smul,one_smul,sub_neg_eq_add] at u
    exact u.resolve_right (not_le.mpr ((hm i).2.trans (add_lt_add_left (e.span k r).1 p)))
  have d := interval_sum cf n (le_add_of_nonneg_right v.le) l
    (fun i z j w c => e.separate i z j w c (m i) (m j))
  rw [pf.intervalIntegral_add_eq x 0,zero_add] at d
  apply le_trans _ d
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  unfold a b
  rw [←intervalIntegral.integral_comp_sub_right f]
  exact intervalIntegral.integral_congr (fun t _ => ((pf.zsmul (m i)).sub_eq t).symm)

end Variation

end

/-! ## Disjoint coherent arcs are paid for by the shorter chord integral -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}
variable {ι : Type*} {S : Finset ι} {A B : ι → ℝ}

theorem coherent_bound (a : Arcs S A B Y.period) (n : 0<d)
    (m : ∀ i∈S,4*d≤c*(B i-A i))
    (w : ∀ i∈S,c*(B i-A i)≤‖Y.curve (B i)-Y.curve (A i)‖) :
    c*(∑ i∈S,(B i-A i))≤2*meanChord Y d := by
  have h := (unit_curve Y).continuous
  have e : Continuous (chordRatio Y d) := by unfold chordRatio;fun_prop
  have z : Function.Periodic (chordRatio Y d) Y.period := by
    intro x
    rw [chordRatio,chordRatio,add_right_comm,Y.curve_periodic _,Y.curve_periodic x]
  have r := a.sum Y.period_pos e (fun _ => div_nonneg (norm_nonneg _) n.le) z
  apply le_trans _ (mul_le_mul_of_nonneg_left r (show (0:ℝ)≤2 by norm_num))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [m i hi,w i hi,arc_chord Y n (a.span i hi).1.le]

theorem factor_quarter (h : 0<H) : factor H≤4*factor (H/4) := by
  have y : 0<factor (H/4) := Real.rpow_pos_of_pos (by positivity) _
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [factor_cube h,mul_pow,factor_cube (by positivity)]
  nlinarith only [sq_nonneg H]

theorem coherent_subarcs (hf : X.IsNormalFEF) (p : 0<T)
    (n : 0<c) (j : 4≤c*H) (e : Arcs S A B (X.length T))
    (m : ∀ i∈S,H*fourthRoot T≤B i-A i)
    (w : ∀ i∈S,c*(B i-A i)≤
      ‖(X.regularPositionAt p.le).closedFrenetCurve.curve (B i)-
        (X.regularPositionAt p.le).closedFrenetCurve.curve (A i)‖) :
    (∑ i∈S,(B i-A i))≤
      (8*chordConstant/c)*(X.length 0+recordEnergy X T*fourthRoot T/factor (c*H)) := by
  have g : 1≤c*H/4 := by linarith
  have h : 0<c*H := by linarith
  have v := fourthRoot_pos p
  have t := coherent_bound (Y:=(X.regularPositionAt p.le).closedFrenetCurve) e
    (show 0<c*H/4*fourthRoot T by positivity)
    (fun i hi => by linarith only [mul_le_mul_of_nonneg_left (m i hi) n.le]) w
  have b := variational_chords hf p g
  have r := (record_at X T).pos p
  let z := recordEnergy X T*fourthRoot T
  have y : z/factor (c*H/4)≤4*(z/factor (c*H)) := by
    have a := factor_quarter h
    have i := zero_lt_one.trans_le (factor_ge g)
    have k := zero_lt_one.trans_le (factor_ge (show 1≤c*H by linarith))
    rw [←mul_div_assoc,div_le_div_iff₀ i k]
    have q := mul_le_mul_of_nonneg_left a (show 0≤z by unfold z;positivity)
    linarith only [q]
  rw [div_mul_eq_mul_div,le_div_iff₀ n,mul_comm _ c]
  have a := mul_le_mul_of_nonneg_left y constant_pos.le
  unfold z at a
  linarith only [t,b,a,mul_nonneg constant_pos.le (X.length_nonneg 0)]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.arc_chord
#print axioms LengthGrowth.LongChords.Variation.Arcs.sum
#print axioms LengthGrowth.LongChords.Variation.coherent_subarcs
