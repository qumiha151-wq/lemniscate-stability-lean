import Migration.Carrier.HeatFourier.HeatSpectrum

/-! # Absolute superposition and Bochner inversion on compact angular domains -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace HeatFourier

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
variable {A B q : ℝ} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}

/-- Pointwise realization with a joint continuous density, valid on the entire time line. -/
structure Records (k : ℕ) (N α A : ℝ) (f : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous (fun p : ℝ × ℝ => U p.1 p.2)
  bound : ∀ ξ q, ‖U ξ q‖ ≤ A * envelope k N ξ
  exact_at : ∀ t q, inverse (fun ξ => U ξ q) t = ↑(damp α t * f t q)

namespace Records

theorem nonneg (h : Records k N α A f U) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.bound 0 0)) (envelope_pos _ _ _)

theorem mono (h : Records k N α A f U) (m : A≤B) : Records k N α B f U :=
  ⟨h.cont,fun ξ q => (h.bound ξ q).trans
    (mul_le_mul_of_nonneg_right m (envelope_pos _ _ _).le),h.exact_at⟩

theorem integrable (h : Records k N α A f U) (n : 2≤N) (l : 1≤k) (q : ℝ) :
    Integrable (fun ξ => U ξ q) := by
  have c : Continuous (fun ξ => U ξ q) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  exact ((envelope_integrable n l).const_mul A).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun ξ => h.bound ξ q)

theorem times {g : ℝ → ℝ} (h : Records k N α A f U) (c : Continuous g)
    (b : ∀ q, |g q|≤B) :
    Records k N α (A*B) (fun t q => f t q * g q) (fun ξ q => U ξ q * ↑(g q)) := by
  refine ⟨h.cont.mul (Complex.continuous_ofReal.comp (c.comp continuous_snd)),?_,?_⟩
  · intro ξ q
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm A B]
    exact mul_le_mul (h.bound _ _) (b _) (abs_nonneg _) ((norm_nonneg _).trans (h.bound ξ q))
  intro t q
  simp only [inverse,←mul_assoc,integral_mul_const]
  have e := h.exact_at t q
  rw [inverse] at e
  rw [e]
  push_cast
  ring

theorem congr (h : Records k N α A f U) (e : ∀ t q, f t q = g t q) :
    Records k N α A g U := by
  rwa [←show f = g from funext fun t => funext (e t)]

end Records

end

/-! ## Absolute interchange of spatial series and temporal Fourier inversion -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
variable {A B q : ℝ} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
namespace Records
variable {ι : Type*} [Countable ι]
variable {P : ι → ℝ} {F : ι → ℝ → ℝ → ℝ} {D : ι → ℝ → ℝ → ℂ}

theorem le_one (k : ℕ) (N ξ : ℝ) : envelope k N ξ ≤ 1 := by
  rw [envelope,one_div]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (abs_nonneg _)) (one_le_pow₀ (scale_ge _ _)))

theorem inverse_series (h : ∀ i, Records k N α (P i) (F i) (D i)) (a : Summable P)
    (n : 2≤N) (l : 1≤k) (t q : ℝ) :
    HasSum (fun i => (↑(damp α t * F i t q):ℂ))
      (inverse (fun ξ => ∑' i, D i ξ q) t) := by
  let R (i : ι) (ξ : ℝ) := kernel (-t) ξ * D i ξ q
  have v (i : ι) : Integrable (R i) := kernel_integrable ((h i).integrable n l q) _
  have m : Summable (fun i => ∫ ξ, ‖R i ξ‖) := by
    apply (a.mul_right (∫ ξ, envelope k N ξ)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    rw [←integral_const_mul]
    apply integral_mono (v i).norm ((envelope_integrable n l).const_mul _)
    intro ξ
    simpa only [R,norm_mul,kernel_norm,one_mul] using (h i).bound ξ q
  have c := (hasSum_integral_of_summable_integral_norm v m).mul_left ((2*π:ℝ):ℂ)⁻¹
  have e (i : ι) : ((2*π:ℝ):ℂ)⁻¹ * (∫ ξ, R i ξ) = (↑(damp α t * F i t q):ℂ) :=
    (h i).exact_at t q
  simp only [e] at c
  simpa only [R,tsum_mul_left,inverse] using c

theorem signal_sum (h : ∀ i, Records k N α (P i) (F i) (D i)) (a : Summable P)
    (n : 2≤N) (l : 1≤k) (t q : ℝ) : Summable (fun i => F i t q) := by
  have e : damp α t ≠ 0 := (exp_pos _).ne'
  have w := (inverse_series h a n l t q).summable
  have u := (Complex.summable_ofReal.mp w).mul_left (damp α t)⁻¹
  simpa only [inv_mul_cancel_left₀ e] using u

theorem series (h : ∀ i, Records k N α (P i) (F i) (D i)) (a : Summable P)
    (n : 2≤N) (l : 1≤k) :
    Records k N α (∑' i, P i) (fun t q => ∑' i, F i t q) (fun ξ q => ∑' i, D i ξ q) := by
  refine ⟨continuous_tsum (fun i => (h i).cont) a ?_,?_,?_⟩
  · intro i z
    exact ((h i).bound _ _).trans (mul_le_of_le_one_right (h i).nonneg (le_one _ _ _))
  · intro ξ q
    have b (i : ι) := (h i).bound ξ q
    have m := a.mul_right (envelope k N ξ)
    have u := m.of_nonneg_of_le (fun _ => norm_nonneg _) b
    rw [←tsum_mul_right]
    exact (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum b m)
  intro t q
  rw [←(inverse_series h a n l t q).tsum_eq,←Complex.ofReal_tsum,tsum_mul_left]

end Records

end

/-! ## Single modes, sums and finite frequency bands -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
variable {A B q : ℝ} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
namespace Records

theorem finite {ι : Type*} {P : ι → ℝ} {F : ι → ℝ → ℝ → ℝ} {D : ι → ℝ → ℝ → ℂ}
    {S : Finset ι} (h : ∀ i∈S, Records k N α (P i) (F i) (D i))
    (n : 2≤N) (l : 1≤k) :
    Records k N α (∑ i∈S, P i) (fun t q => ∑ i∈S, F i t q) (fun ξ q => ∑ i∈S, D i ξ q) := by
  have e := series (P:=fun i : ↥S => P i) (F:=fun i => F i) (D:=fun i => D i)
    (fun i => h i i.property) (hasSum_fintype _).summable n l
  have u (t q : ℝ) := S.sum_coe_sort (fun i => F i t q)
  have v (ξ q : ℝ) := S.sum_coe_sort (fun i => D i ξ q)
  simpa only [tsum_fintype,u,v,Finset.sum_coe_sort] using e

theorem plus (h : Records k N α A f U) (d : Records k N α B g V)
    (n : 2≤N) (l : 1≤k) :
    Records k N α (A+B) (fun t q => f t q + g t q) (fun ξ q => U ξ q + V ξ q) := by
  refine ⟨h.cont.add d.cont,?_,?_⟩
  · intro ξ q
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.bound _ _) (d.bound _ _))
  intro t q
  simp only [inverse,mul_add,integral_add (kernel_integrable (h.integrable n l q) (-t))
    (kernel_integrable (d.integrable n l q) (-t))]
  have u := h.exact_at t q
  have v := d.exact_at t q
  rw [inverse] at u v
  rw [u,v,Complex.ofReal_add]

end Records

theorem one_mode (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J) (l : 1≤k) (N : ℝ) :
    Records k N α (fee J * r^j * scale N r ^ k)
      (fun t _ => Reflection.jet J j r t) (fun ξ _ => multiplier J j α r ξ) := by
  obtain ⟨c,_,e⟩ := recover a b (j:=j) (J:=J) (by omega)
  exact ⟨c.comp continuous_fst,fun ξ _ => decay a b w N ξ,fun t _ => congrFun e t⟩

theorem low_mode (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J) (l : 1≤k)
    (u : r≤N^2) :
    Records k N α (fee J * 2^k * r^j)
      (fun t _ => Reflection.jet J j r t) (fun ξ _ => multiplier J j α r ξ) :=
  { one_mode a b w l N with bound := fun ξ _ => low_decay a b w u ξ }

end

/-! ## Bochner inversion on arbitrary compact angular domains -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
variable {A B q : ℝ} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
namespace Records
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def restrict (h : Records k N α A f U) (φ : C(X,ℝ)) : C(ℝ,C(X,ℂ)) :=
  ContinuousMap.curry ⟨_,h.cont.comp
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd))⟩

theorem restrict_bound (h : Records k N α A f U) (φ : C(X,ℝ)) (ξ : ℝ) :
    ‖h.restrict φ ξ‖ ≤ A * envelope k N ξ :=
  ((h.restrict φ ξ).norm_le (mul_nonneg h.nonneg (envelope_pos _ _ _).le)).mpr
    (fun x => h.bound ξ (φ x))

theorem bochner (h : Records k N α A f U) (φ : C(X,ℝ)) (n : 2≤N) (l : 1≤k) :
    Integrable (h.restrict φ) ∧ ∀ t : ℝ,
      Integrable (fun ξ => kernel (-t) ξ • h.restrict φ ξ) ∧
      ∀ x : X, (((2*π:ℝ):ℂ)⁻¹ • ∫ ξ, kernel (-t) ξ • h.restrict φ ξ) x =
        ↑(damp α t * f t (φ x)) := by
  have i : Integrable (h.restrict φ) := ((envelope_integrable n l).const_mul A).mono'
    (h.restrict φ).continuous.aestronglyMeasurable (Eventually.of_forall (h.restrict_bound φ))
  refine ⟨i,fun t => ?_⟩
  have c : Continuous (kernel (-t)) := by unfold kernel; fun_prop
  have u : Integrable (fun ξ => kernel (-t) ξ • h.restrict φ ξ) :=
    i.norm.mono' (c.aestronglyMeasurable.smul i.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by simp [norm_smul,kernel_norm])
  refine ⟨u,fun x => ?_⟩
  rw [ContinuousMap.smul_apply,ContinuousMap.integral_apply u]
  exact h.exact_at t (φ x)

end Records

end

end HeatFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.HeatFourier.Records.times
#print axioms MigrationGeometry.Carrier.HeatFourier.Records.integrable
#print axioms MigrationGeometry.Carrier.HeatFourier.Records.inverse_series
#print axioms MigrationGeometry.Carrier.HeatFourier.Records.series
#print axioms MigrationGeometry.Carrier.HeatFourier.Records.finite
#print axioms MigrationGeometry.Carrier.HeatFourier.low_mode
#print axioms MigrationGeometry.Carrier.HeatFourier.Records.bochner
