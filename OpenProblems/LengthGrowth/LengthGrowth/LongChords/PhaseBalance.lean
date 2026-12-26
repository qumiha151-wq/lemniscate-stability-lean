import LengthGrowth.LongChords.PhaseSupports

/-! # Exact weak balance laws and the fourth-root estimate -/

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
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}

def charge (P : ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (s t : ℝ) :=
  pair P (deriv f) (X t)-pair P (deriv f) (X s)

theorem parts (i : AbsolutelyContinuousOnInterval f 0 P) (e : f P=f 0)
    (j : AbsolutelyContinuousOnInterval g 0 P) (k : g P=g 0)
    (d : ∀ᵐ s,s∈uIoc 0 P → deriv g s=u s) :
    pair P (deriv f) g = -pair P f u := by
  have h := i.integral_mul_deriv_eq_deriv_mul j
  rw [e,k,sub_self,zero_sub] at h
  have l := intervalIntegral.integral_congr_ae (μ:=volume) (f:=fun s => f s*deriv g s)
    (g:=fun s => f s*u s) (a:=0) (b:=P) (by filter_upwards [d] with s h i; rw [h i])
  rw [l] at h
  unfold pair
  linarith only [h]

/-- The weak time equation is imposed on a single full-measure set. The
primitive N majorizes the time integral of squared speed in each component. -/
structure Motion (a b β : ℝ) (G : Set ℝ) (D N : ℝ → ℝ)
    (Z : ℝ → Slice P) (X Y : ℝ → ℝ → ℝ) : Prop where
  clock : Clock a b G D N
  coeff : 0<β
  first : Path P a b G N X (fun t => (Z t).velocity β (Z t).x)
  second : Path P a b G N Y (fun t => (Z t).velocity β (Z t).y)
  tx : ∀ t∈G,∀ᵐ s,s∈uIoc 0 P → deriv (X t) s=(Z t).tangent (Z t).x s
  ty : ∀ t∈G,∀ᵐ s,s∈uIoc 0 P → deriv (Y t) s=(Z t).tangent (Z t).y s

def Tested (P d : ℝ) (f : ℝ → ℝ) := Sq P (deriv f) ∧ normSq P (deriv f)≤d
structure Admissible (G : Set ℝ) (D : ℝ → ℝ) (Z : ℝ → Slice P) (c d : ℝ) : Prop where
  pos : 0≤c
  lower : ∀ t∈G,∀ s∈Icc 0 P,c*(Z t).u s^4≤d
  first : ∀ t∈G,Tested P (D t) ((Z t).grad c d (Z t).x)
  second : ∀ t∈G,Tested P (D t) ((Z t).grad c d (Z t).y)

variable (mtn : Motion a b β G D N Z X Y)
include mtn
theorem Motion.lower (h : Admissible G D Z c d) (i : s∈G) (j : t∈G) :
    charge P ((Z s).grad c d (Z s).x) X s t+charge P ((Z s).grad c d (Z s).y) Y s t ≤
    (Z t).cost c d-(Z s).cost c d := by
  have a := (Z s).grad_ac c d (Z s).ax
  have b := (Z s).grad_ac c d (Z s).ay
  have l := (Z s).grad_loop c d (Z s).loopX
  have k := (Z s).grad_loop c d (Z s).loopY
  have ui := Ioo_subset_Icc_self (mtn.clock.good i)
  have uj := Ioo_subset_Icc_self (mtn.clock.good j)
  unfold charge
  rw [parts a l (mtn.first.spatial _ uj) (mtn.first.loop _ j) (mtn.tx _ j),
    parts b k (mtn.second.spatial _ uj) (mtn.second.loop _ j) (mtn.ty _ j),
    parts a l (mtn.first.spatial _ ui) (mtn.first.loop _ i) (mtn.tx _ i),
    parts b k (mtn.second.spatial _ ui) (mtn.second.loop _ i) (mtn.ty _ i)]
  linarith only [(Z s).support (Z t) h.pos (h.lower s i)]

end Time
end Phase

end

/-! ## Identification of the energy derivative by affine observations -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable (mtn : Motion a b β G D N Z X Y)
include mtn

theorem Motion.trace (h : Admissible G D Z c d) :
    ∃ l,Trace a b G (fun t => (Z t).cost c d) (fun t => (Z t).rate c d β) l := by
  apply mtn.clock.chain
  constructor
  intro s i
  have p := (Z s).period
  obtain ⟨u,u₁⟩ := h.first _ i
  obtain ⟨v,v₁⟩ := h.second _ i
  refine ⟨fun t => charge P ((Z s).grad c d (Z s).x) X s t+
    charge P ((Z s).grad c d (Z s).y) Y s t,?_,?_,?_,?_⟩
  · exact ((mtn.first.observation mtn.clock p u).sub continuousOn_const).add
      ((mtn.second.observation mtn.clock p v).sub continuousOn_const)
  · simp [charge]
  · rw [←(Z s).rate_pair c d β u v (mtn.first.speed _ i) (mtn.second.speed _ i)]
    exact ((mtn.first.weak s i _ u).sub_const _).fun_add ((mtn.second.weak s i _ v).sub_const _)
  intro t j
  refine ⟨mtn.lower h i j,(abs_add_le _ _).trans ?_⟩
  have l := Ioo_subset_Icc_self (mtn.clock.good i)
  have k := Ioo_subset_Icc_self (mtn.clock.good j)
  unfold charge
  linarith only [mtn.first.diff p u l k,mtn.second.diff p v l k,
    mul_le_mul_of_nonneg_left u₁ (abs_nonneg (t-s)),
    mul_le_mul_of_nonneg_left v₁ (abs_nonneg (t-s))]

theorem Motion.identities (h : Admissible G D Z 0 1) (k : Admissible G D Z 1 K) :
    ∃ m l,Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) m ∧
      Trace a b G (fun t => (Z t).size/β) (fun t => 3*(Z t).expansion) l := by
  obtain ⟨u,hu,u₁,u₂⟩ := mtn.trace h
  obtain ⟨v,hv,v₁,v₂⟩ := mtn.trace k
  simp only [Slice.cost,Slice.rate,zero_mul,one_mul,zero_add] at u₁ u₂ v₁ v₂
  refine ⟨fun s => v s-K*u s,fun s => β⁻¹*u s,⟨hv.sub (hu.const_mul K),?_,?_⟩,
    hu.const_mul _,?_,?_⟩
  · intro s j
    simp only [v₁ j,u₁ j,add_sub_cancel_right]
  · filter_upwards [u₂,v₂] with s i j w
    simpa only [add_sub_cancel_right] using (j w).fun_sub ((i w).const_mul K)
  · intro s j
    simp only [u₁ j,div_eq_inv_mul]
  · filter_upwards [u₂] with s i w
    exact ((i w).const_mul β⁻¹).congr_deriv (by have := mtn.coeff; field_simp)

end Time
end Phase

end

/-! ## Strict increase from an almost everywhere positive derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}

theorem strict_of_deriv (h : AbsolutelyContinuousOnInterval f a b)
    (p : ∀ᵐ s,s∈Ioo a b → 0<deriv f s) : StrictMonoOn f (Icc a b) := by
  intro s i t j l
  have u := h.mono (show uIcc s t ⊆ uIcc a b by
    rw [uIcc_of_le l.le,uIcc_of_le (i.1.trans i.2)];exact Icc_subset_Icc i.1 j.2)
  have q : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo i.1 j.2
  have r : 0≤ᵐ[volume.restrict (Ioc s t)] deriv f := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_of_ae p,ae_restrict_mem measurableSet_Ioo] with x a b
    exact (a (q b)).le
  rw [←sub_pos,←u.integral_deriv_eq_sub,intervalIntegral.integral_of_le l.le,
    setIntegral_pos_iff_support_of_nonneg_ae r u.intervalIntegrable_deriv.1]
  apply lt_of_lt_of_le (b:=volume (Ioo s t))
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr l)
  apply measure_mono_ae
  filter_upwards [p] with x k
  intro e
  exact ⟨(k (q e)).ne',Ioo_subset_Ioc_self e⟩

theorem grow (w : Clock a b G D N) (l : Trace a b G (fun t => (Z t).size/β)
    (fun t => 3*(Z t).expansion) f) : StrictMonoOn f (Icc a b) := by
  apply strict_of_deriv l.1
  filter_upwards [l.2.2,w.full] with t d _ j
  rw [(d j).deriv]
  exact mul_pos (by norm_num) (Z t).expansion_pos

theorem decay (e : 0<β) (l : Trace a b G (fun t => (Z t).mass)
    (fun t => -3*β*(Z t).diss) f) : StrictAntiOn f (Icc a b) := by
  have u : StrictMonoOn (fun s => -1*f s) (Icc a b) := by
    apply strict_of_deriv (l.1.const_mul _)
    filter_upwards [l.2.2] with t d j
    rw [((d j).const_mul (-1)).deriv]
    have m := (Z t).mass_pos
    have p := (Z t).period
    have a : 0<(Z t).diss := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) (Z t).coercive) (by positivity)
    nlinarith only [mul_pos e a]
  intro s i t j h
  simpa using u i j h

end Time
end Phase

end

/-! ## Absolute continuity and the inverse fourth power estimate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}

theorem inverse_ac (h : AbsolutelyContinuousOnInterval f a b) (d : 0<m)
    (v : ∀ s∈uIcc a b,m≤f s) :
    AbsolutelyContinuousOnInterval (fun s => (f s)⁻¹) a b := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε e
  obtain ⟨δ,k,l⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp h (ε*(m*m)) (by positivity)
  refine ⟨δ,k,fun E j p => ?_⟩
  have i := l E j p
  apply lt_of_le_of_lt _ ((div_lt_iff₀ (show 0<m*m by positivity)).mpr i)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n r
  obtain ⟨x,y⟩ := j.1 n r
  have a := d.trans_le (v _ x)
  have b := d.trans_le (v _ y)
  rw [Real.dist_eq,inv_sub_inv a.ne' b.ne',abs_div,abs_of_pos (mul_pos a b),
    Real.dist_eq,abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (mul_le_mul (v _ x) (v _ y) d.le a.le)

theorem fourth_deriv (p : 0<P) (d : 0<f s) (i : HasDerivAt f c s)
    (l : 24*β*f s^5≤25*P^6*(-c)) :
    96*β/(25*P^6)≤deriv (fun t => (f t)⁻¹^4) s := by
  have j := (i.inv d.ne').fun_pow 4
  simp only [Pi.inv_def,Nat.cast_ofNat] at j
  rw [j.deriv,show (4:ℕ)-1=3 by rfl]
  field_simp
  linarith only [l]

theorem inverse_bound (e : 0<β) (w : Clock a b G D N)
    (l : Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) f)
    (j : t∈Icc a b) (k : 0<f t) :
    (t-a)*(96*β/(25*P^6))≤(f t)⁻¹^4-(f a)⁻¹^4 := by
  have p := (Z t).period
  have h : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left (by
    rwa [uIcc_of_le w.span.le])
  have m (s) (i : s∈uIcc a t) : f t≤f s := by
    have u := h i
    rw [uIcc_of_le w.span.le] at u
    rw [uIcc_of_le j.1] at i
    exact (decay e l).antitoneOn u j i.2
  have v := inverse_ac (l.1.mono h) k m
  have n : AbsolutelyContinuousOnInterval (fun s => (f s)⁻¹^4) a t := by
    simpa only [pow_succ,pow_zero,one_mul] using ((v.fun_mul v).fun_mul v).fun_mul v
  rw [←n.integral_deriv_eq_sub]
  have c := intervalIntegral.integral_mono_ae_restrict j.1
    (intervalIntegrable_const (c:=96*β/(25*P^6))) n.intervalIntegrable_deriv
  rw [intervalIntegral.integral_const,smul_eq_mul] at c
  apply c
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae l.2.2,ae_restrict_of_ae w.full,
    ae_restrict_mem measurableSet_Ioo] with s d i r
  have y := Ioo_subset_Ioo (le_refl a) j.2 r
  have o := i y
  apply fourth_deriv p (k.trans_le (m s (by rw [uIcc_of_le j.1];exact Ioo_subset_Icc_self r))) (d y)
  rw [l.2.1 o]
  linarith only [mul_le_mul_of_nonneg_left (Z s).coercive e.le]

end Time
end Phase

end

/-! ## Passing from positive initial times to the fourth-root estimate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}

def Energy (P β a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (Z : ℝ → Slice P) (G : Set ℝ) (D N : ℝ → ℝ),
    Clock a b G D N ∧ Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) f

theorem Energy.estimate (e : 0<β) (h : Energy P β a b f) (j : t∈Icc a b)
    (k : 0<f t) : (t-a)*(96*β/(25*P^6))≤(f t)⁻¹^4 := by
  obtain ⟨_,_,_,_,w,l⟩ := h
  exact (inverse_bound e w l j k).trans (sub_le_self _ (by positivity))

theorem fourth_root (e : 0<β) (d : 0<t) (h : ∀ a∈Ioo 0 t,Energy P β a t f) :
    f t ≤ (25/(96*β))^((1:ℝ)/4)*P^((3:ℝ)/2)*t^(-(1:ℝ)/4) := by
  obtain ⟨s,i⟩ := nonempty_Ioo.mpr d
  obtain ⟨z,_,_,_,_⟩ := h s i
  have p := (z t).period
  by_cases k : 0<f t
  · have u : t*(96*β/(25*P^6))≤(f t)⁻¹^4 := by
      have l : Tendsto (fun x : ℝ => (t-x)*(96*β/(25*P^6))) (𝓝[>] 0)
          (𝓝 ((t-0)*(96*β/(25*P^6)))) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)
      rw [sub_zero] at l
      apply le_of_tendsto l
      filter_upwards [Ioo_mem_nhdsGT d] with a j
      exact (h a j).estimate e (right_mem_Icc.mpr j.2.le) k
    have m : f t^4≤25/(96*β)*P^6*t⁻¹ := by
      field_simp at u ⊢
      linarith only [u]
    have g := Real.rpow_le_rpow (by positivity) m (show (0:ℝ)≤1/4 by norm_num)
    rw [←Real.rpow_natCast_mul k.le,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul p.le,
      Real.inv_rpow d.le] at g
    rw [neg_div,Real.rpow_neg d.le]
    norm_num at g
    exact g
  exact (not_lt.mp k).trans (by positivity)

variable (mtn : Motion a b β G D N Z X Y)
include mtn

theorem Motion.balance (h : Admissible G D Z 0 1) (k : Admissible G D Z 1 K) :
    ∃ m l,Energy P β a b m ∧ StrictAntiOn m (Icc a b) ∧ StrictMonoOn l (Icc a b) ∧
      Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) m ∧
      Trace a b G (fun t => (Z t).size/β) (fun t => 3*(Z t).expansion) l := by
  obtain ⟨m,l,u,v⟩ := mtn.identities h k
  exact ⟨m,l,⟨Z,G,D,N,mtn.clock,u⟩,decay mtn.coeff u,grow mtn.clock v,u,v⟩

end Time
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Time.Motion.lower
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.trace
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.identities
#print axioms LengthGrowth.LongChords.Phase.Time.strict_of_deriv
#print axioms LengthGrowth.LongChords.Phase.Time.grow
#print axioms LengthGrowth.LongChords.Phase.Time.decay
#print axioms LengthGrowth.LongChords.Phase.Time.inverse_ac
#print axioms LengthGrowth.LongChords.Phase.Time.fourth_deriv
#print axioms LengthGrowth.LongChords.Phase.Time.inverse_bound
#print axioms LengthGrowth.LongChords.Phase.Time.Energy.estimate
#print axioms LengthGrowth.LongChords.Phase.Time.fourth_root
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.balance
