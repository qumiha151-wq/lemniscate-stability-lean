import Migration.Carrier.WaveFlow.PatchBounds

/-! # Joint control of the height and divergence remainders at every negative time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

/-- Global amplitude, inverse wave count, slow coordinate. -/
abbrev Point := ℝ × ℝ × ℝ
abbrev Field := Point → Waves

def dh (f : Field) (z : Point) := deriv (fun h => f (z.1,h,z.2.2)) z.2.1
def ds (f : Field) (z : Point) := deriv (fun q => f (z.1,z.2.1,q)) z.2.2

structure Small (K : Set ℝ) (δ : ℝ) (f : Field) : Prop where
  smooth : ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K, ContDiffAt ℝ ∞ f (l,h,q)
  zero : ∀ h q : ℝ, f (0,h,q) = 0

variable {F G : Field} {K : Set ℝ} {δ l h q : ℝ}

theorem h_partial (d : DifferentiableAt ℝ F (l,h,q)) :
    HasDerivAt (fun y => F (l,y,q)) (fderiv ℝ F (l,h,q) (0,1,0)) h :=
  d.hasFDerivAt.comp_hasDerivAt h ((hasDerivAt_const h l).prodMk
    ((hasDerivAt_id' h).prodMk (hasDerivAt_const h q)))

theorem s_partial (d : DifferentiableAt ℝ F (l,h,q)) :
    HasDerivAt (fun y => F (l,h,y)) (fderiv ℝ F (l,h,q) (0,0,1)) q :=
  d.hasFDerivAt.comp_hasDerivAt q ((hasDerivAt_const q l).prodMk
    ((hasDerivAt_const q h).prodMk (hasDerivAt_id' q)))

theorem h_smooth {z : Point} (d : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (dh F) z := by
  have a : ContDiffAt ℝ ∞ (fun v => fderiv ℝ F v (0,1,0)) z :=
    (d.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
  apply a.congr_of_eventuallyEq
  filter_upwards [(d.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by simp)] with v b
  exact (h_partial (b.differentiableAt one_ne_zero)).deriv

theorem s_smooth {z : Point} (d : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (ds F) z := by
  have a : ContDiffAt ℝ ∞ (fun v => fderiv ℝ F v (0,0,1)) z :=
    (d.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
  apply a.congr_of_eventuallyEq
  filter_upwards [(d.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by simp)] with v b
  exact (s_partial (b.differentiableAt one_ne_zero)).deriv

namespace Small

theorem hdiff (a : Small K δ F) : Small K δ (dh F) :=
  ⟨fun _ hl _ hh _ k => h_smooth (a.smooth _ hl _ hh _ k),
    fun h q => by simp [dh,a.zero]⟩

theorem sdiff (a : Small K δ F) : Small K δ (ds F) :=
  ⟨fun _ hl _ hh _ k => s_smooth (a.smooth _ hl _ hh _ k),
    fun h q => by simp [ds,a.zero]⟩

theorem restrict (a : Small K δ F) {d : ℝ} (h : d≤δ) : Small K d F :=
  ⟨fun _ hl => a.smooth _ (hl.trans h),a.zero⟩

theorem add (a : Small K δ F) (b : Small K δ G) : Small K δ (fun z => F z + G z) :=
  ⟨fun _ u _ v _ k => (a.smooth _ u _ v _ k).add (b.smooth _ u _ v _ k),
    fun _ _ => by rw [a.zero,b.zero,add_zero]⟩

theorem sub (a : Small K δ F) (b : Small K δ G) : Small K δ (fun z => F z - G z) :=
  ⟨fun _ u _ v _ k => (a.smooth _ u _ v _ k).sub (b.smooth _ u _ v _ k),
    fun _ _ => by rw [a.zero,b.zero,sub_zero]⟩

theorem mul (a : Small K δ F) (b : Small K δ G) :
    Small K δ (fun z => times (F z) (G z)) := by
  refine ⟨fun l u h v q k => ?_,fun _ _ => by rw [a.zero,b.zero,map_zero]⟩
  have r : ContDiff ℝ ∞ (fun p : Waves × Waves => times p.1 p.2) :=
    times_diff contDiff_fst contDiff_snd
  exact ContDiffAt.comp (f:=fun z => (F z,G z)) (l,h,q)
    (g:=fun p : Waves × Waves => times p.1 p.2) r.contDiffAt
    ((a.smooth _ u _ v _ k).prodMk (b.smooth _ u _ v _ k))

theorem plus (a : Small K δ F) (b : Small K δ G) :
    Small K δ (fun z => plusOne (F z) (G z)) := b.add (a.mul b)

theorem scale (a : Small K δ F) {f : Point → ℝ} (b : ContDiff ℝ ∞ f) :
    Small K δ (fun z => f z • F z) :=
  ⟨fun _ u _ v _ k => b.contDiffAt.smul (a.smooth _ u _ v _ k),
    fun _ _ => by rw [a.zero,smul_zero]⟩

end Small
end Slow

end

/-! ## Uniform linear and quadratic estimates at the inverse wave count zero -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
variable {F G : Field} {K : Set ℝ} {δ l h q : ℝ}

namespace Small

theorem bound (d : Small K δ F) (k : IsCompact K) (p : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K, ‖F (l,h,q)‖ ≤ C*|l| := by
  have b : ContinuousOn (fun z => fderiv ℝ F z (1,0,0))
      (Icc (-δ) δ ×ˢ Icc (-1) 1 ×ˢ K) := by
    rintro ⟨l,h,q⟩ ⟨i,j,m⟩
    have u := d.smooth l (abs_le.mpr i) h (abs_le.mpr j) q m
    exact ((u.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffAt_const (c:=((1,0,0):Point)))).continuousAt.continuousWithinAt
  obtain ⟨C,u⟩ := (isCompact_Icc.prod (isCompact_Icc.prod k)).exists_bound_of_continuousOn b
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun l hl h hh q hq => ?_⟩
  have v (t : ℝ) (i : t ∈ Icc (-δ) δ) :
      HasDerivAt (fun y => F (y,h,q)) (fderiv ℝ F (t,h,q) (1,0,0)) t :=
    (d.smooth t (abs_le.mpr i) h hh q hq).differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
        (hasDerivAt_const t (h,q)))
  have w := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y => F (y,h,q)) (C:=max C 1) (fun _ i => (v _ i).differentiableAt)
    (fun t i => by rw [(v t i).deriv]
                   exact (u (t,h,q) ⟨i,abs_le.mp hh,hq⟩).trans (le_max_left ..))
    (abs_le.mp (show |(0:ℝ)|≤δ by simpa using p.le)) (abs_le.mp hl)
  simpa only [d.zero,sub_zero,Real.norm_eq_abs] using w

theorem step (d : Small K δ F) (k : IsCompact K) (p : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K,
      ‖F (l,h,q)-F (l,0,q)‖ ≤ C*|l| * |h| := by
  obtain ⟨C,c,r⟩ := d.hdiff.bound k p
  refine ⟨C,c,fun l hl h hh q hq => ?_⟩
  have z (y : ℝ) (m : y ∈ Icc (-|h|) |h|) :=
    h_partial ((d.smooth l hl y ((abs_le.mpr m).trans hh) q hq).differentiableAt (by simp))
  have w := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y => F (l,y,q)) (C:=C*|l|) (fun _ i => (z _ i).differentiableAt)
    (fun t i => r l hl t ((abs_le.mpr i).trans hh) q hq)
    (abs_le.mp (by simp : |(0:ℝ)|≤|h|)) (abs_le.mp le_rfl)
  simpa only [sub_zero,Real.norm_eq_abs] using w

theorem taylor (d : Small K δ F) (k : IsCompact K) (p : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K,
      ‖F (l,h,q)-F (l,0,q)-h • dh F (l,0,q)‖ ≤ C*|l| * h^2 := by
  obtain ⟨C,c,r⟩ := d.hdiff.step k p
  refine ⟨C,c,fun l hl h hh q hq => ?_⟩
  let A := fun y => F (l,y,q)-y • dh F (l,0,q)
  have z (y : ℝ) (m : y ∈ Icc (-|h|) |h|) :
      HasDerivAt A (dh F (l,y,q)-dh F (l,0,q)) y := by
    have a := h_partial ((d.smooth l hl y ((abs_le.mpr m).trans hh) q hq).differentiableAt (by simp))
    apply (a.sub ((hasDerivAt_id' y).smul_const (dh F (l,0,q)))).congr_deriv
    rw [one_smul,←a.deriv]
    rfl
  have w := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_deriv_le
    (f:=A) (C:=C*|l| * |h|) (fun _ i => (z _ i).differentiableAt)
    (fun t i => by
      rw [(z t i).deriv]
      exact (r l hl t ((abs_le.mpr i).trans hh) q hq).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr i) (by positivity)))
    (abs_le.mp (by simp : |(0:ℝ)|≤|h|)) (abs_le.mp le_rfl)
  simpa only [A,zero_smul,sub_zero,Real.norm_eq_abs,mul_assoc,←pow_two,sq_abs,
    sub_right_comm (F (l,h,q)) (h • dh F (l,0,q))] using w

end Small
end Slow

end

/-! ## Sharp decay of the first-order height and divergence remainders -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
variable {F G : Field} {K : Set ℝ} {δ l h q : ℝ}

theorem val_h {F : Field} (c : ContDiffAt ℝ ∞ F (l,h,q)) (r x : ℝ) :
    HasDerivAt (fun z => val (F (l,z,q)) r x) (val (dh F (l,h,q)) r x) h :=
  (view (-r) x).hasFDerivAt.comp_hasDerivAt _ (h_partial
    (c.differentiableAt (by simp))).differentiableAt.hasDerivAt

theorem val_s {F : Field} (c : ContDiffAt ℝ ∞ F (l,h,q)) (r x : ℝ) :
    HasDerivAt (fun z => val (F (l,h,z)) r x) (val (ds F (l,h,q)) r x) q :=
  (view (-r) x).hasFDerivAt.comp_hasDerivAt _ (s_partial
    (c.differentiableAt (by simp))).differentiableAt.hasDerivAt

def rem (F : Field) (l h q : ℝ) :=
  F (l,h,q) - F (l,0,q) - h • dh F (l,0,q)

def decayFactor (r : ℝ) := Real.exp (r/2)

theorem at_bound (hr : r≤0) (v : Waves) (x : ℝ) :
    |val v r x| ≤ decayFactor r * ‖v‖ := by
  have h := view_bound (-r) x v
  rw [fall_eq (neg_nonneg.mpr hr),neg_neg] at h
  exact h

theorem at_bound_x (hr : r≤0) (v : Waves) (x : ℝ) :
    |deriv (val v r) x| ≤ decayFactor r * ‖v‖ := by
  unfold val view
  rw [(jet_deriv 0 _ _ _).deriv]
  have h := jet_bound 1 (-r) x v
  rw [fall_eq (neg_nonneg.mpr hr),neg_neg,Nat.factorial_one,Nat.cast_one,mul_one] at h
  exact h

theorem scale_pos (r : ℝ) : 0 < decayFactor r := Real.exp_pos _

theorem Small.remainder (d : Small K δ F) (k : IsCompact K) (p : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K, ∀ r : ℝ, r≤0 → ∀ x,
      |val (rem F l h q) r x| ≤ C * |l| * h^2 * decayFactor r ∧
      |deriv (val (rem F l h q) r) x| ≤ C * |l| * h^2 * decayFactor r := by
  obtain ⟨C,c,r⟩ := d.taylor k p
  refine ⟨C,c,fun l hl h hh q hq t ht x => ?_⟩
  have b : decayFactor t * ‖rem F l h q‖ ≤ C * |l| * h^2 * decayFactor t := by
    rw [mul_comm _ (decayFactor t)]
    exact mul_le_mul_of_nonneg_left (r l hl h hh q hq) (scale_pos _).le
  exact ⟨(at_bound ht _ x).trans b,(at_bound_x ht _ x).trans b⟩

def massJet (β : ℝ → ℝ) (F : Field) (z : Point) :=
  ds F z + (2*β z.2.2) • F z

theorem Small.massJet_smooth (d : Small K δ F) {β : ℝ → ℝ} (b : ContDiff ℝ ∞ β) :
    Small K δ (massJet β F) :=
  d.sdiff.add (d.scale (contDiff_const.mul (b.comp contDiff_snd.snd)))

def massRem (β : ℝ → ℝ) (F : Field) (l h q r x : ℝ) :=
  -(deriv (val (rem F l h q) r) x) -
    h * (val (massJet β F (l,h,q)) r x - val (massJet β F (l,0,q)) r x)

theorem Small.mass_remainder (d : Small K δ F) (k : IsCompact K) (p : 0<δ)
    {β : ℝ → ℝ} (b : ContDiff ℝ ∞ β) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ h : ℝ, |h|≤1 → ∀ q ∈ K, ∀ r : ℝ, r≤0 → ∀ x,
      |massRem β F l h q r x| ≤ C * |l| * h^2 * decayFactor r := by
  obtain ⟨C,c,u⟩ := d.remainder k p
  obtain ⟨D,f,v⟩ := (d.massJet_smooth b).step k p
  refine ⟨C+D,by positivity,fun l hl h hh q hq r hr x => ?_⟩
  have a := (at_bound hr _ x).trans
    (mul_le_mul_of_nonneg_left (v l hl h hh q hq) (scale_pos _).le)
  unfold val at a
  rw [map_sub] at a
  apply (abs_sub ..).trans
  rw [abs_neg,abs_mul]
  apply (add_le_add (u l hl h hh q hq r hr x).2
    (mul_le_mul_of_nonneg_left a (abs_nonneg h))).trans_eq
  ring_nf
  simp only [sq_abs]
  ring

end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.hdiff
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.sdiff
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.step
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.taylor
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.remainder
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Small.mass_remainder
