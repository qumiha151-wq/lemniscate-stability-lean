import Migration.Carrier.ArcGauge.ArclengthRate

/-! # Moving inverse arclength coordinates and their time derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def label (γ : ℝ → ℂ) := Function.invFun (coordinate γ)
def point (X : ℝ → ℝ → ℂ) (t x : ℝ) := label (X t) x

theorem onto_lift {f : ℝ → ℝ} (c : Continuous f)
    (d : ∀ x, f (x+2*π) = f x + 2*π) : Function.Surjective f := by
  have h : Function.Periodic (fun x => f x - x) (2*π) :=
    fun x => by dsimp only; rw [d]; ring
  have u := isCompact_Icc (a:=0) (b:=0+2*π)
  obtain ⟨K,l⟩ := u.exists_bound_of_continuousOn (c.sub continuous_id).continuousOn
  have b (x : ℝ) : -K ≤ f x-x ∧ f x-x ≤ K := by
    obtain ⟨y,w,v⟩ := h.exists_mem_Ico cycle_pos x 0
    rw [v,← abs_le,← Real.norm_eq_abs]
    exact l y (Ico_subset_Icc_self w)
  intro y
  have n : y-K ≤ y+K := by linarith [b y]
  obtain ⟨x,_,e⟩ := intermediate_value_Icc n c.continuousOn
    (show y ∈ Icc (f (y-K)) (f (y+K)) from
      ⟨by linarith [(b (y-K)).2],by linarith [(b (y+K)).1]⟩)
  exact ⟨x,e⟩

variable (d : Immersion a b X) (h : t ∈ Icc a b)
include d h

theorem coord_pos (x : ℝ) : 0 < Flow.speed (X t) x / stretch (X t) :=
  div_pos (norm_pos_iff.mpr (d.speed _ h _)) (stretch_pos d h)

theorem coord_strict : StrictMono (coordinate (X t)) :=
  strictMono_of_deriv_pos fun y => (coord_pos d h y).trans_eq (coord_x d h y).deriv.symm

theorem coord_label (x : ℝ) : coordinate (X t) (point X t x) = x :=
  Function.rightInverse_invFun (onto_lift (at_slice (coordinate_cont d) h) (coord_shift d h)) x

theorem label_coord (x : ℝ) : point X t (coordinate (X t) x) = x :=
  Function.leftInverse_invFun (coord_strict d h).injective x

theorem point_shift (x : ℝ) : point X t (x+2*π) = point X t x + 2*π := by
  apply (coord_strict d h).injective
  rw [coord_shift d h,coord_label d h,coord_label d h]

theorem point_zero : point X t 0 = 0 := by
  simpa [coordinate,lengthTo] using label_coord d h 0

omit h in
theorem point_cont : Continuous (family a b (point X)) := by
  have e (r : ℝ) : Continuous (fun q : Cylinder a b => coordinate (X q.1) r) :=
    (coordinate_cont d).comp (continuous_fst.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro q
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r l
    have m := coord_strict d q.1.property l
    rw [show family a b (point X) q = point X q.1 q.2 from rfl,coord_label d q.1.property] at m
    filter_upwards [(isOpen_lt (e r) continuous_snd).mem_nhds m] with u v
    exact (coord_strict d u.1.property).lt_iff_lt.mp (by
      change coordinate (X u.1) r < coordinate (X u.1) (point X u.1 u.2)
      rw [coord_label d u.1.property]; exact v)
  intro r l
  have m := coord_strict d q.1.property l
  rw [show family a b (point X) q = point X q.1 q.2 from rfl,coord_label d q.1.property] at m
  filter_upwards [(isOpen_lt continuous_snd (e r)).mem_nhds m] with u v
  exact (coord_strict d u.1.property).lt_iff_lt.mp (by
    change coordinate (X u.1) (point X u.1 u.2) < coordinate (X u.1) r
    rw [coord_label d u.1.property]; exact v)

theorem point_x (x : ℝ) :
    HasDerivAt (point X t) ((Flow.speed (X t) (point X t x) / stretch (X t))⁻¹) x :=
  HasDerivAt.of_local_left_inverse (at_slice (point_cont d) h).continuousAt
    (coord_x d h _) (coord_pos d h _).ne' (Eventually.of_forall (coord_label d h))

end

/-! ## A moving-label chain rule valid up to either time face -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U D : ℝ → ℝ → E} {q : ℝ → ℝ} {β : E}

def sampleSlope (D : ℝ → ℝ → E) (z s y : ℝ) :=
  ∫ u in (0:ℝ)..1, D s ((y-z)*u+z)

omit [CompleteSpace E] in
theorem sample_cont (d : Continuous (family a b D)) (z : ℝ) :
    Continuous (family a b (sampleSlope D z)) := by
  have c : Continuous (fun p : Cylinder a b × ℝ => (p.1.1,(p.1.2-z)*p.2+z)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun p : Cylinder a b => fun u => D p.1 ((p.2-z)*u+z)) (d.comp c) continuous_const

theorem sample_eq (D : ℝ → ℝ → E) (t x : ℝ) : sampleSlope D x t x = D t x := by
  simp [sampleSlope,intervalIntegral.integral_const]

theorem sample_exact (d : Continuous (family a b D))
    (k : ∀ s ∈ Icc a b, ∀ x, HasDerivAt (U s) (D s x) x) (w : s ∈ Icc a b)
    (x y : ℝ) : U s y - U s x = (y-x) • sampleSlope D x s y := by
  rw [sampleSlope,intervalIntegral.smul_integral_comp_mul_add (D s),mul_zero,zero_add,
    mul_one,sub_add_cancel,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => k s w u)
      ((at_slice d w).intervalIntegrable _ _)]

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem evaluate_cont (d : Continuous (family a b D)) (u : ContinuousWithinAt q (Icc a b) t)
    (h : t ∈ Icc a b) : ContinuousWithinAt (fun s => D s (q s)) (Icc a b) t :=
  ((on_product (f:=D)).mp d _ ⟨h,mem_univ _⟩).comp
    (continuousWithinAt_id.prodMk u) (fun _ p => ⟨p,mem_univ _⟩)

theorem sample_limit (d : Continuous (family a b D)) (u : ContinuousWithinAt q (Icc a b) t)
    (h : t ∈ Icc a b) :
    Tendsto (fun s => sampleSlope D (q t) s (q s))
      (𝓝[Icc a b \ {t}] t) (𝓝 (D t (q t))) := by
  have w := (evaluate_cont (sample_cont d (q t)) u h).mono
    (sdiff_subset : Icc a b \ {t} ⊆ _)
  simpa only [ContinuousWithinAt,sample_eq] using w

theorem moving_derivative (d : Continuous (family a b D))
    (k : ∀ s ∈ Icc a b, ∀ x, HasDerivAt (U s) (D s x) x)
    (h : t ∈ Icc a b) (w : HasDerivWithinAt (fun s => U s (q t)) β (Icc a b) t)
    (l : HasDerivWithinAt q r (Icc a b) t) :
    HasDerivWithinAt (fun s => U s (q s)) (β + r • D t (q t)) (Icc a b) t := by
  have m := sample_limit d l.continuousWithinAt h
  rw [hasDerivWithinAt_iff_tendsto_slope] at w l ⊢
  apply (w.add (l.smul m)).congr'
  filter_upwards [self_mem_nhdsWithin] with s u
  simp only [slope_def_module,smul_eq_mul,← smul_smul,← smul_add,← sample_exact d k u.1]
  rw [sub_add_sub_cancel']

end

/-! ## Time derivative of moving inverse labels without a joint differentiability hypothesis -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {U D : ℝ → ℝ → ℝ} {q y₀ : ℝ → ℝ} {β : ℝ}

theorem implicit_derivative (d : Continuous (family a b D))
    (k : ∀ s ∈ Icc a b, ∀ x, HasDerivAt (U s) (D s x) x)
    (h : t ∈ Icc a b) (w : HasDerivWithinAt (fun s => U s (q t)) β (Icc a b) t)
    (m : ContinuousWithinAt q (Icc a b) t) (n : D t (q t) ≠ 0)
    (e : ∀ s ∈ Icc a b, U s (q s) = y₀ s) (l : HasDerivWithinAt y₀ r (Icc a b) t) :
    HasDerivWithinAt q ((r-β) / D t (q t)) (Icc a b) t := by
  have g := sample_limit d m h
  rw [hasDerivWithinAt_iff_tendsto_slope] at w l ⊢
  apply ((l.sub w).div g n).congr'
  filter_upwards [self_mem_nhdsWithin,g.eventually_ne n] with s u v
  have j := sample_exact d k u.1 (q t) (q s)
  rw [e s u.1,smul_eq_mul] at j
  simp only [Pi.div_apply,slope_def_field,← e _ h]
  rw [← sub_div,sub_sub_sub_cancel_right,j,mul_div_right_comm,mul_div_cancel_right₀ _ v]

theorem coord_slope_cont (d : Immersion a b X) :
    Continuous (family a b (fun s x => Flow.speed (X s) x / stretch (X s))) :=
  (speed_cont d).div ((stretch_cont d).comp continuous_fst)
    (fun q => (stretch_pos d q.1.property).ne')

def change (κ : ℝ) (γ V : ℝ → ℂ) (r x : ℝ) :=
  (stretch γ*r - slide γ V x + slide γ V 0 + tangentFlux κ γ x) / Flow.speed γ x

theorem point_time (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (p : a < b) (h : t ∈ Icc a b) (l : HasDerivWithinAt y₀ r (Icc a b) t) :
    HasDerivWithinAt (fun s => point X s (y₀ s))
      (change κ (X t) (V t) r (point X t (y₀ t))) (Icc a b) t := by
  have c := evaluate_cont (point_cont d) l.continuousWithinAt h
  apply (implicit_derivative (coord_slope_cont d) (fun _ k => coord_x d k) h
    (coordinate_time d v p h _) c (coord_pos d h _).ne' (fun _ k => coord_label d k _) l).congr_deriv
  have i := (stretch_pos d h).ne'
  unfold change
  rw [div_div_eq_mul_div]
  congr 1
  field_simp
  ring

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.point_cont
#print axioms MigrationGeometry.Carrier.ArcGauge.point_x
#print axioms MigrationGeometry.Carrier.ArcGauge.moving_derivative
#print axioms MigrationGeometry.Carrier.ArcGauge.implicit_derivative
#print axioms MigrationGeometry.Carrier.ArcGauge.point_time
