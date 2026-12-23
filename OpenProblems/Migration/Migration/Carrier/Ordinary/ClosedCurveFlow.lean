import Migration.Carrier.Ordinary.PhysicalJourney
import Migration.Carrier.ProjectedVelocity

/-! # One smooth positive-time free elastic motion for all integer turning numbers -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Smoothing AffineCell
variable {a b : ℝ} {γ : ℝ → ℂ}
namespace Journey
variable (A : Journey γ)

theorem jet_rows (j : ℕ) :
    Rows 0 A.H j A.angle ∧ Rows 0 A.H j (fun t _ => A.speed t) := by
  induction j with
  | zero =>
    exact ⟨start_rows (fun _ _ _ _ => A.angle_slab ..),row_const_time A.speed_cont⟩
  | succ j ih =>
    obtain ⟨v,w⟩ := ih
    have f := (w.pow 4).inv (fun t _ _ => pow_ne_zero _ (A.pos t).ne')
    exact ⟨v.gain (f.mul (row_angle v)) (fun _ k => A.angle_rate k),
      w.gain (f.mul ((row_neg w).mul (row_average (row_stress v))))
        (fun _ k _ => A.speed_rate k)⟩

def rate (t x : ℝ) :=
  (A.speed t ^ 4)⁻¹ • (A.speed t • AngleRecovery.velocity (A.angle t) x)

theorem rate_d (i : t ∈ Ioo 0 A.H) (x : ℝ) :
    HasDerivAt (fun s => A.curve s x) (A.rate t x) t := by
  have v := A.frame.motion (A.base)
    (A.interior i) (A.base_d _) x
  apply (v.scomp t (A.time_rate i)).congr_deriv
  simp only [rate,speed,angle,Complex.real_smul]

theorem rate_rows (j : ℕ) : Rows 0 A.H j A.rate := by
  obtain ⟨c,w⟩ := A.jet_rows j
  exact ((w.pow 4).inv (fun t _ _ => pow_ne_zero _ (A.pos t).ne')).smul
    (w.smul (row_velocity c))

theorem curve_rows (j : ℕ) : Rows 0 A.H j (A.curve) := by
  induction j with
  | zero => exact start_rows (fun _ _ _ _ => A.slab ..)
  | succ j ih => exact ih.gain (A.rate_rows j) fun _ i => A.rate_d i

theorem smooth (i : t ∈ Ioo 0 A.H) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (A.curve)) (t,x) :=
  Rows.finish A.curve_rows i x

theorem physical_law (i : t ∈ Ioo 0 A.H) (x : ℝ) :
    HasDerivAt (fun s => A.curve s x)
      ((tangentRate (A.angle t) x / A.speed t ^ 3) • Flow.tangent (A.curve t) x -
        Flow.force (A.curve t) x • Flow.normal (A.curve t) x) t := by
  have v := A.frame.reconstructed_normal_law (A.base)
    (A.interior i) (A.pos t) (A.base_d _) x
  apply (v.scomp t (A.time_rate i)).congr_deriv
  change (A.speed t ^ 4)⁻¹ • ((A.speed t*tangentRate (A.angle t) x) •
    Flow.tangent (A.curve t) x - (A.speed t ^ 4*Flow.force (A.curve t) x) •
      Flow.normal (A.curve t) x) = _
  rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel_left₀ (pow_ne_zero _ (A.pos t).ne')]
  congr 2
  field_simp [(A.pos t).ne']

open Modulation

theorem free (i : t ∈ Ioo 0 A.H) (x : ℝ) : normalDefect (A.curve) t x = 0 := by
  have p := Flow.tangent_unit (A.nonzero t) x
  have y : inner ℝ (Flow.normal (A.curve t) x) (Flow.tangent (A.curve t) x) = 0 := by
    rw [Flow.normal,normal_pair,Complex.conj_mul',p,Complex.ofReal_one,one_pow,Complex.one_im]
  have u : ‖Flow.normal (A.curve t) x‖ = 1 := by rw [Flow.normal,norm_mul,p,Complex.norm_I,one_mul]
  rw [normalDefect,defect,(A.physical_law i x).deriv,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,y,real_inner_self_eq_norm_sq,u]
  ring

end Journey

end

/-! ## A physical extension preserves position and tangential speed -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

variable {γ : ℝ → ℂ}

theorem Pathway.strict (p : Pathway h m θ) (hr : 0 < r) :
    StrictMono (runTime r (raised m θ)) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(p.clock_rate r t).deriv]
  exact pow_pos (metric_positive hr _ _) _

/-- Equality of phase histories fixes both the position and the tangential
speed, without a new choice of base point or spatial parametrization. -/
theorem overlap {r₀ : ℝ} {c d : ℝ → ℝ} (strict : StrictMono (runTime r₀ ψ))
    (eq : ∀ t ∈ Icc 0 h, ψ t = θ t) (hc : NativeClock r₀ h θ c) (hd : NativeClock r₀ k ψ d)
    (γ : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc 0 (runTime r₀ θ h)) (hu : t ∈ Icc 0 (runTime r₀ ψ k)) :
    d t = c t ∧ mapX γ r₀ ψ d t = mapX γ r₀ θ c t ∧ mapA r₀ ψ d t = mapA r₀ θ c t := by
  obtain ⟨inc, inv⟩ := hc.read t ht
  have sub (s : ℝ) (hs : s ∈ Icc 0 (c t)) : s ∈ Icc 0 h :=
    ⟨hs.1, hs.2.trans inc.2⟩
  have same : d t = c t := by
    apply strict.injective
    rw [(hd.read t hu).2, runTime_congr (fun s hs => eq s (sub s hs)) inc.1, inv]
  have rad (s : ℝ) (hs : s ∈ Icc 0 h) :
      radiusFromPhase r₀ ψ s = radiusFromPhase r₀ θ s := by
    have int : (∫ u in (0:ℝ)..s, AngleRecovery.average (AngleRecovery.stress (ψ u))) =
        ∫ u in (0:ℝ)..s, AngleRecovery.average (AngleRecovery.stress (θ u)) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hs.1] at hu
      simp only [eq u ⟨hu.1,hu.2.trans hs.2⟩]
    simp only [radiusFromPhase, int]
  have base : movingBase (γ 0) 0 (radiusFromPhase r₀ ψ) ψ (c t) =
      movingBase (γ 0) 0 (radiusFromPhase r₀ θ) θ (c t) := by
    unfold movingBase
    apply congrArg ((γ 0) + ·)
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le inc.1] at hu
    simp only [eq u (sub u hu), rad u (sub u hu)]
  refine ⟨same, ?_, ?_⟩
  · funext x
    simp only [mapX, positionFromPhase, density, same, base, rad _ inc, eq _ inc]
  · funext x
    simp only [mapA, same, rad _ inc, eq _ inc]

namespace Journey
variable (A : Journey γ)

def drift := mapA A.r A.φ A.time

theorem elastic (hp : 0 < A.H) : ElasticSlab γ A.H A.curve A.drift :=
  ⟨hp,A.start,A.curve_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    fun _ i => ⟨A.cycle i,(A.slab 0 A.H 5).slices _ i,A.nonzero _⟩,fun _ i => A.physical_law i⟩

theorem prolong (hp : 0 < A.H) (ht : 0 < T) :
    ∃ B : Journey γ, T ≤ B.H ∧ A.H ≤ B.H ∧ ∀ t ∈ Icc 0 A.H,
      B.curve t = A.curve t ∧ B.drift t = A.drift t := by
  have hh : 0 < A.h := by
    apply (A.path.strict A.data.pos).lt_iff_lt.mp
    rw [runTime_zero]
    exact hp
  obtain ⟨k,ψ,hk,q,eq,done⟩ := A.path.extend hh A.data.pos A.data.closed ht
  obtain ⟨w,c⟩ := q.inverse A.data.pos (hh.trans_le hk)
  have d : Prepared γ A.n A.r (ψ 0) := by rw [eq 0 ⟨le_rfl,hh.le⟩]; exact A.data
  let B : Journey γ := ⟨A.n,A.r,k,ψ,w,d,q,c⟩
  have e (t : ℝ) (i : t ∈ Icc 0 A.h) : raised A.n ψ t = A.φ t := by rw [φ,raised,raised,eq t i]
  have j : A.H ≤ B.H := by
    unfold H
    rw [←runTime_congr e hh.le]
    exact q.clock_mono A.r hk
  refine ⟨B,done,j,?_⟩
  intro t i
  exact (overlap (q.strict A.data.pos) e A.clock c γ i ⟨i.1,i.2.trans j⟩).2

end Journey

end

/-! ## A global free elastic motion in the given labels, in every degree -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Flow RestartDuhamel.MaterialGauge
variable {γ : ℝ → ℂ} {n : ℤ} {u v a b : ℝ → ℝ} {P : ℝ} {Z : ℝ → ℝ → ℂ} {z₀ : ℂ}

/-- A single solution for all positive times, with its entire first segment retained. -/
theorem Journey.entire (A : Journey γ) (hp : 0 < A.H) :
    ∃ X V, (∀ T : ℝ, 0 < T → ElasticSlab γ T X V) ∧
      (∀ t ∈ Icc 0 A.H, X t = A.curve t ∧ V t = A.drift t) ∧
      ∀ t : ℝ, 0 < t → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry X) (t,x) := by
  let W := {D : Journey γ // 0 < D.H}
  have next (n : ℕ) (D : W) : ∃ E : W, (n:ℝ)+1 ≤ E.val.H ∧ D.val.H ≤ E.val.H ∧
      ∀ t ∈ Icc 0 D.val.H, E.val.curve t = D.val.curve t ∧ E.val.drift t = D.val.drift t := by
    obtain ⟨E,d,h,e⟩ := D.val.prolong D.property (show 0 < (n:ℝ)+1 by positivity)
    exact ⟨⟨E,D.property.trans_le h⟩,d,h,e⟩
  choose step hs using next
  let seq : ℕ → W := Nat.rec ⟨A,hp⟩ step
  let D := fun n => (seq n).val
  have mono : Monotone (fun n => (D n).H) := monotone_nat_of_le_succ fun n => (hs n (seq n)).2.1
  have same (n m : ℕ) (le : n ≤ m) (t : ℝ) (it : t ∈ Icc 0 (D n).H) :
      (D m).curve t = (D n).curve t ∧ (D m).drift t = (D n).drift t := by
    induction m,le using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ m hnm ih =>
      obtain ⟨f,g⟩ := (hs m (seq m)).2.2 t ⟨it.1,it.2.trans (mono hnm)⟩
      exact ⟨f.trans ih.1,g.trans ih.2⟩
  have cof (t : ℝ) : ∃ n, t < (D n).H := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ⟨n+1,(hn.trans (lt_add_one _)).trans_le (hs n (seq n)).1⟩
  obtain ⟨X,V,e,z⟩ := slab_union (H:=fun n => (D n).H)
    (X:=fun n => (D n).curve) (A:=fun n => (D n).drift)
    (fun n => (D n).elastic (seq n).property) (fun n m l t i _ => same n m l t i) cof
  refine ⟨X,V,e,z 0,?_⟩
  intro t ht x
  obtain ⟨n,i⟩ := cof t
  apply ((D n).smooth ⟨ht,i⟩ x).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 (D n).H from ⟨ht,i⟩))] with u hu
  exact congrFun (z n u.1 (Ioo_subset_Icc_self hu)).1 u.2

/-- The initial map is prescribed pointwise, with any integer tangent degree. -/
theorem global_closed (per : Function.Periodic γ PhysicalModes.period) (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ x, deriv γ x ≠ 0) :
    ∃ X V, (∀ T : ℝ, 0 < T → ElasticSlab γ T X V) ∧
      ∀ t : ℝ, 0 < t → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry X) (t,x) := by
  obtain ⟨L,sur,c,l,sh,n,r,f,p⟩ := prepare PhysicalModes.period_pos per sm reg
  obtain ⟨A,a⟩ := p.travel zero_lt_one
  obtain ⟨Y,U,e,_,d⟩ := A.entire (zero_lt_one.trans a)
  obtain ⟨X,V,v,eq⟩ := global_original_labels sur c l sh e
  let E := ((strictMono_of_deriv_pos l).orderIsoOfSurjective L sur).toHomeomorph
  let q : ℝ → ℝ := E.symm
  have dq : ContDiff ℝ ∞ q := E.contDiff_symm_deriv (fun s => (l s).ne')
    (fun s => (c.differentiable (by simp) s).hasDerivAt) c
  have recov : Function.uncurry X = Function.uncurry Y ∘ fun p : ℝ × ℝ => (p.1,q p.2) := by
    funext z
    change X z.1 z.2 = Y z.1 (q z.2)
    rw [←eq,Function.comp_apply,show L (q z.2) = z.2 from E.apply_symm_apply z.2]
  refine ⟨X,V,v,fun t ht x => ?_⟩
  rw [recov]
  exact (d t ht (q x)).comp (t,x) (f:=fun p : ℝ × ℝ => (p.1,q p.2))
    (contDiffAt_fst.prodMk (dq.contDiffAt.comp _ contDiffAt_snd))

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.Journey.free
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.smooth
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.prolong
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.elastic
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.entire
#print axioms MigrationGeometry.Carrier.Ordinary.global_closed
