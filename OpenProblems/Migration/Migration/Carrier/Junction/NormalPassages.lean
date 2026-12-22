import Migration.Carrier.Junction.IntrinsicVelocity

/-! # Pointwise free normal velocity through both junctions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Junction

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison
variable {u v : ℂ} {τ : Icc a b}

variable {V W : ℝ → ℝ → ℂ}

def NormalAt (X : ℝ → ℝ → ℂ) (κ t : ℝ) (J : Set ℝ) :=
  ∀ x, HasDerivWithinAt (fun s => inner ℝ (Flow.normal (X t) x) (X s x))
    (normalSpeed κ (X t) x) J t

/-- Differentiate the displacement against the normal fixed at the observation
time. This definition also makes sense at a change of tangential gauge. -/
structure NormalMotion (a b κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop extends Immersion a b X where
  normal : ∀ t ∈ Icc a b, NormalAt X κ t (Icc a b)

theorem Segment.motion (d : Segment a b κ X) (p : a < b) : NormalMotion a b κ X := by
  obtain ⟨V,y⟩ := d.faces p
  refine ⟨d.immersion,?_⟩
  intro t h x
  have q := (hasDerivWithinAt_const t (Icc a b) (Flow.normal (X t) x)).inner ℝ
    (y.time t h x)
  rwa [inner_zero_left,add_zero,y.normal t h] at q

theorem NormalMotion.join (h : a ≤ t) (k : t ≤ b)
    (d : NormalMotion a t κ X) (e : NormalMotion t b κ X) :
    NormalMotion a b κ X := by
  refine ⟨Immersion.join h k d.toImmersion e.toImmersion,?_⟩
  intro s w x
  rcases lt_trichotomy s t with r|r|r
  · exact (d.normal s ⟨w.1,r.le⟩ x).mono_of_mem_nhdsWithin
      ((mem_nhdsWithin_iff_exists_mem_nhds_inter).mpr
        ⟨Iio t,Iio_mem_nhds r,fun _ z => ⟨z.2.1,z.1.le⟩⟩)
  · subst s
    have u := (d.normal t (right_mem_Icc.mpr h) x).union (e.normal t (left_mem_Icc.mpr k) x)
    rwa [Icc_union_Icc_eq_Icc h k] at u
  exact (e.normal s ⟨r.le,w.2⟩ x).mono_of_mem_nhdsWithin
    ((mem_nhdsWithin_iff_exists_mem_nhds_inter).mpr
      ⟨Ioi t,Ioi_mem_nhds r,fun _ z => ⟨z.1.le,z.2.2⟩⟩)

theorem Across.free (d : Across a b S 0 X) : NormalMotion a S 0 X :=
  NormalMotion.join d.before.le (d.after.trans d.later).le (d.early.motion d.before)
    (NormalMotion.join d.after.le d.later.le (d.middle.motion d.after) (d.late.motion d.later))

theorem NormalMotion.speed_at (d : NormalMotion a b κ X) (h : t ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => inner ℝ (Flow.normal (X t) x) (X s x))
      (normalSpeed κ (X t) x) t :=
  (d.normal t (Ioo_subset_Icc_self h) x).hasDerivAt (Icc_mem_nhds h.1 h.2)

theorem tangential_jump (n : deriv γ x ≠ 0)
    (e : inner ℝ (Flow.normal γ x) u = inner ℝ (Flow.normal γ x) v) :
    u-v = ((u-v)/deriv γ x).re • deriv γ x := by
  have h : (u-v)/deriv γ x = (((u-v)/deriv γ x).re:ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    apply (mul_eq_zero.mp ?_).resolve_left (norm_ne_zero_iff.mpr n)
    rw [normal_ratio n,inner_sub_right,e,sub_self]
  rw [Complex.real_smul,← h,div_mul_cancel₀ _ n]

theorem FaceVelocity.jump (d : FaceVelocity a t κ X V) (e : FaceVelocity t b κ X W)
    (i : Immersion a b X) (h : t ∈ Icc a b) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x, V t x-W t x = r x • deriv (X t) x := by
  have n := i.speed t h
  have c := (i.space h).continuous_deriv (by decide)
  have v : Continuous (V t) := d.cont.comp (continuous_const.prodMk continuous_id)
  have w : Continuous (W t) := e.cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨_,Complex.continuous_re.comp ((v.sub w).div c n),?_⟩
  exact fun x => tangential_jump (n x) ((d.normal _ (right_mem_Icc.mpr h.1) x).trans
    (e.normal _ (left_mem_Icc.mpr h.2) x).symm)

end

/-! ## Pointwise free normal velocity throughout a strict passage -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector Departure
variable {P X₀ U : Comparison.Sequence} {ε α δ η μ : ℝ} {D : Branch}
  {W : Background Y A 0} {ν : ℂ} {n : ℕ}

/-- A single spatially regular motion. The projected derivative is a
two-sided derivative also at both junctions. -/
structure Passage (ν : ℂ) (B a b c : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  pieces : Across a b c 0 X
  normal : NormalMotion a c 0 X
  margin : ∃ l δ, 0 < δ ∧ Gap.Window ν l B δ (X a) (X c)

theorem Passage.ratio (p : Passage ν B a b S X) :
    B < Gap.gap ν (X a) (X S) / Repeat.length (X a) := by
  obtain ⟨_,_,d,h⟩ := p.margin
  exact h.ratio d.le

theorem Passage.initial (p : Passage ν B a b S X) : Gap.Embedded (X a) := by
  obtain ⟨_,_,_,h⟩ := p.margin
  exact h.init

theorem Passage.at_time (p : Passage ν B a b S X) (h : t ∈ Ioo a S) (x : ℝ) :
    HasDerivAt (fun s => inner ℝ (Flow.normal (X t) x) (X s x))
      (-Flow.force (X t) x) t := by
  simpa only [normalSpeed,zero_mul,zero_sub] using p.normal.speed_at h x

theorem Event.passage {l : ℝ} (w : Event ν B S l δ η γ) (c : 0 < δ) (p : 0 ≤ η) :
    ∃ a b X, X a = γ ∧ Passage ν B a b (b+S) X := by
  obtain ⟨a,b,H,_,_,z⟩ := w
  obtain ⟨X,e,_,d,_,h,_⟩ := z 0 (by simpa)
  exact ⟨a,b,X,e,d,d.free,l,δ,c,h⟩

theorem free_passages (D : Branch) (l : 0 < ε) (c : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (y : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (q : PhaseSimple Y A 0)
    (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (a : α ∈ Ioo A 0) (p : ‖ν‖ = 1)
    (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S))
    (o : ∃ᶠ d in 𝓝[>] (0:ℝ), Releases (Y 0) D d) :
    ∃ I : ℕ → ℝ → ℂ,
      (∀ᶠ n : ℕ in atTop, ∃ a b H, H a = I n ∧ Passage ν B a b (b+S) H) ∧
      Tendsto (fun n => Repeat.length (I n)) atTop (𝓝 (Repeat.length (Y α)/drift)) := by
  obtain ⟨P,_,_,_,_,f,j,_,_,t₀,u⟩ := assembled_family D l c h y m q s b e a p g o
  exact ⟨initialCurve P α,t₀.mono fun _ z => z.passage f j.le,u⟩

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.Across.free
#print axioms MigrationGeometry.Carrier.Junction.NormalMotion.speed_at
#print axioms MigrationGeometry.Carrier.Junction.FaceVelocity.jump
#print axioms MigrationGeometry.Carrier.Junction.Passage.at_time
#print axioms MigrationGeometry.Carrier.Junction.Passage.ratio
#print axioms MigrationGeometry.Carrier.Junction.free_passages
