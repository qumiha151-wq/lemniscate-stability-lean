import Migration.Carrier.Macroscopic.NearbyEvolution

/-! # Macroscopic stability about a smooth regular free flow -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {u : Wiener.Field a b} {κ t : ℝ}

structure Benchmark (S : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  cyclic : Cyclic X
  thick : ∃ δ > 0, RegularOn X (Icc 0 (S+δ))
  law : ∀ t ∈ Icc 0 S, ∀ x, normalDefect X t x = 0

variable {δ : ℝ}

def stopTime (S δ t : ℝ) := t * (1 - Real.smoothTransition ((t-S)/δ))

theorem stopTime_eq (p : 0 < δ) (h : t ≤ S) : stopTime S δ t = t := by
  simp [stopTime,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le)]

theorem stopTime_range (s : 0 ≤ S) (p : 0 < δ) (h : 0 ≤ t) :
    stopTime S δ t ∈ Icc 0 (S+δ) := by
  unfold stopTime
  refine ⟨mul_nonneg h (sub_nonneg.mpr (Real.smoothTransition.le_one _)),?_⟩
  rcases le_total t (S+δ) with v|v
  · exact (mul_le_of_le_one_right h
      (sub_le_self 1 (Real.smoothTransition.nonneg _))).trans v
  rw [Real.smoothTransition.one_of_one_le ((one_le_div p).mpr (by linarith)),sub_self,mul_zero]
  exact add_nonneg s p.le

theorem smooth_stop (S δ : ℝ) : ContDiff ℝ ∞ (stopTime S δ) :=
  contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)))

def extendSlice (S δ : ℝ) (X : ℝ → ℝ → ℂ) (q : Site) := X (stopTime S δ q.1) q.2.2

theorem smooth_extension (s : 0 ≤ S) (p : 0 < δ) (c : Cyclic X)
    (d : ∀ t ∈ Icc 0 (S+δ), ∀ x, ContDiffAt ℝ ∞ (Function.uncurry X) (t,x)) :
    Smooth (extendSlice S δ X) := by
  refine ⟨?_,fun q => ?_,fun q => ?_⟩
  · intro q h
    exact (d _ (stopTime_range s p h) q.2.2).comp q
      (((smooth_stop S δ).contDiffAt.comp q contDiffAt_fst).prodMk
        (contDiffAt_snd.comp q contDiffAt_snd))
  · simp [extendSlice,fy]
  · simpa [extendSlice,fx] using c (stopTime S δ q.1) q.2.2

theorem read_extension (p : 0 < δ) (X : ℝ → ℝ → ℂ) (q : Cylinder 0 S) :
    extendSlice S δ X (observe 1 q.1 q.2) = X q.1 q.2 :=
  congrArg (fun t => X t q.2) (stopTime_eq p q.1.property.2)

end

/-! ## The reference velocity, gauge and principal coefficient -/

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {u : Wiener.Field a b} {κ t : ℝ}

variable {δ : ℝ}

def slide (S : ℝ) (X : ℝ → ℝ → ℂ) (q : Cylinder 0 S) :=
  (Comparison.rate (Comparison.raw X q.1 q.2)).re

def reference (S : ℝ) (X : ℝ → ℝ → ℂ) := base X (slide S X)

theorem cylinder_bound {f : Site → ℂ} {g : Wiener.Field 0 S} (h : Smooth f)
    (e : ∀ q : Cylinder 0 S, f (observe 1 q.1 q.2) = g q) :
    ∃ K, 0 ≤ K ∧ Cap 1 4 g K := by
  obtain ⟨K,k,c⟩ := h.uniform S 4
  have z : readAt f 1 = g := funext e
  exact ⟨K,k,z ▸ c (Subset.rfl : Icc 0 S ⊆ Icc 0 S) (by decide : (0:ℤ) < 1)⟩

theorem reference_parameters (s : 0 ≤ S) (p : 0 < δ) (d : RegularOn X (Icc 0 (S+δ)))
    (c : Cyclic X) :
    (∃ K, Corrector.Bounded 1 4 (reference S X) K) ∧
    ∃ α, StrongInverse S 1 α ∧ coeff (reference S X) = material α 1 := by
  have z := smooth_extension s p c.spatial (fun t h x => da_smooth (d.smooth t h x))
  have u (q : Site) (h : 0 ≤ q.1) : extendSlice S δ (da X) q ≠ 0 :=
    d.regular _ (stopTime_range s p h) _
  have w (q : Cylinder 0 S) : da X q.1 q.2 ≠ 0 := by
    rw [← read_extension p (da X) q]
    exact u _ q.1.property.1
  constructor
  · have a := smooth_extension s p c.spatial.spatial
      (fun t h x => da_smooth (da_smooth (d.smooth t h x)))
    have b := smooth_extension s p c.spatial.spatial.spatial
      (fun t h x => da_smooth (da_smooth (da_smooth (d.smooth t h x))))
    have v := smooth_extension s p c.spatial.spatial.spatial.spatial
      (fun t h x => da_smooth (da_smooth (da_smooth (da_smooth (d.smooth t h x)))))
    have l := smooth_extension s p c.temporal (fun t h x => dt_smooth (d.smooth t h x))
    have g : Smooth (fun q : Site => Comparison.raw X (stopTime S δ q.1) q.2.2) :=
      z.prod (a.prod (b.prod (v.prod l)))
    have r := g.comp (k:=Comparison.rate) (fun q h => rate_smooth (u q h))
    have m := smooth_cpx (r.comp (k:=Complex.re) (fun _ _ => Complex.reCLM.contDiff.contDiffAt))
    have y := z.comp (k:=fun z => z⁻¹) (fun q h => contDiffAt_id.inv (u q h))
    obtain ⟨k₁,h₁,r₁⟩ := cylinder_bound (g:=(reference S X).z) z (read_extension p _)
    obtain ⟨k₂,h₂,r₂⟩ := cylinder_bound (g:=(reference S X).z₂) a (read_extension p _)
    obtain ⟨k₃,h₃,r₃⟩ := cylinder_bound (g:=(reference S X).z₃) b (read_extension p _)
    obtain ⟨k₄,h₄,r₄⟩ := cylinder_bound (g:=(reference S X).z₄) v (read_extension p _)
    obtain ⟨k₅,h₅,r₅⟩ := cylinder_bound (g:=(reference S X).z⁻¹) y
      (fun q => congrArg Inv.inv (read_extension p (da X) q))
    obtain ⟨k₆,h₆,r₆⟩ := cylinder_bound (g:=(reference S X).tangent) m
      (fun q => congrArg (fun t => ((Comparison.rate (Comparison.raw X t q.2)).re : ℂ))
        (stopTime_eq p q.1.property.2))
    let K := 1+k₁+k₂+k₃+k₄+k₅+k₆
    have i : 1 ≤ K := by unfold K; linarith
    refine ⟨K,i,r₁.enlarge (by unfold K; linarith),r₅.enlarge (by unfold K; linarith),
      funext (fun q => mul_inv_cancel₀ (w q)),r₂.enlarge (by unfold K; linarith),
      r₃.enlarge (by unfold K; linarith),r₄.enlarge (by unfold K; linarith),
      r₆.enlarge (by unfold K; linarith),(Wiener.Bound.zero 1 4 _).enlarge (zero_le_one.trans i)⟩
  have h := z.comp (k:=speedScale) (fun q e => speedScale_smooth (u q e))
  refine ⟨_,strong_inverse h (fun q e => speedScale_pos (u q e.1)) 1,?_⟩
  exact funext (fun q => congrArg (fun z => (speedScale z : ℂ)) (read_extension p (da X) q).symm)

end

/-! ## Uniform macroscopic comparison for perturbed initial curves and small penalties -/

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {u : Wiener.Field a b} {κ t : ℝ}

theorem Benchmark.regular (h : Benchmark S X) : RegularOn X (Icc 0 S) := by
  obtain ⟨δ,p,d⟩ := h.thick
  have u : Icc 0 S ⊆ Icc 0 (S+δ) := Icc_subset_Icc le_rfl (le_add_of_nonneg_right p.le)
  exact ⟨fun t e => d.smooth t (u e),fun t e => d.regular t (u e)⟩

theorem Benchmark.exact (h : Benchmark S X) :
    Corrector.original (velocity X) (reference S X) = 0 := by
  funext q
  have n := h.regular.regular q.1 q.1.property q.2
  have d : ContDiff ℝ 4 (X q.1) :=
    Fourth.finite (smooth_slice (h.regular.smooth q.1 q.1.property)) 4
  rw [reference,measured_free q n,Comparison.residual,slide,
    sub_eq_zero.mpr ((rate_real d n).mp (h.law _ q.1.property _)),zero_mul]
  rfl

/-- A single threshold works for every initial curve with finite fifth norm.
Only the first norm of the displacement has to be small. -/
theorem second_comparison (s : 0 ≤ S) (h : Benchmark S X) (p : 0 < ε) :
    ∃ A η, 0 < A ∧ 0 < η ∧
      ∀ φ, Trace (φ-X 0) A → ∀ κ : ℝ, |κ| ≤ η →
      ∃ Y, Y 0 = φ ∧ NearMotion 0 S 1 κ X Y ε := by
  obtain ⟨δ,v,d⟩ := h.thick
  obtain ⟨⟨K,k⟩,α,o,e⟩ := reference_parameters s v d h.cyclic
  obtain ⟨L,D,m,l,r,f,w⟩ := TraceSpace.uniform_trace s k.one o
  have z : Cap 1 4 (Corrector.original (velocity X) (reference S X)) 0 :=
    h.exact.symm ▸ Wiener.Bound.zero 1 4 _
  let A := min m (ε/D)
  have a : 0 < A := lt_min f (div_pos p r)
  have j := zero_le_one.trans k.one
  obtain ⟨η,y,u⟩ := small_target a (pow_nonneg j 3)
  refine ⟨A,min 1 η,a,lt_min zero_lt_one y,?_⟩
  intro φ q κ b
  have g : 0+|κ| *K^3 ≤ A := by
    rw [zero_add,mul_comm]
    exact u κ (b.trans (min_le_right _ _))
  obtain ⟨B,i⟩ := q.high
  obtain ⟨R,t,Y,x⟩ := w s Subset.rfl (by decide : (0:ℤ) < 1)
    (k.penalize (b.trans (min_le_left _ _))) e a (min_le_left _ _)
    ((lower_cap (penalty_price k rfl z κ) (by decide : 1 ≤ 4)).enlarge g) q.low i
  refine ⟨_,(initial_placement x).trans (add_sub_cancel _ _),?_⟩
  have b₀ := h.regular
  have b₁ := deformed_motion x
    (fun a e y => (time_slice (b₀.smooth a (Ioo_subset_Icc_self e) y)).differentiableAt)
    (by decide) (zero_lt_one.trans_le t) (by linarith)
    (fun t u => Fourth.finite (smooth_slice (b₀.smooth t u)) 5)
    (fun t _ => by simpa using h.cyclic t)
  exact b₁.enlarge (by rw [mul_comm]; exact (le_div_iff₀ r).mp (min_le_right _ _))

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.smooth_extension
#print axioms MigrationGeometry.Carrier.Macroscopic.reference_parameters
#print axioms MigrationGeometry.Carrier.Macroscopic.Benchmark.exact
#print axioms MigrationGeometry.Carrier.Macroscopic.second_comparison
