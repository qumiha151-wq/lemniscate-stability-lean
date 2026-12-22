import Migration.Carrier.Departure.AncientCell
import Migration.Carrier.Departure.CurvedVariation
import Migration.Carrier.GroundEvolution

/-! # Entry of the nonlinear ancient flow into the strict straightening region -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable (V : Jet) (δ : ℝ)

theorem ratio_amp {r δ : ℝ} (a : r ∈ Ioo (0:ℝ) δ) : r/δ ∈ Ioo (0:ℝ) 1 :=
  have h := a.1.trans a.2
  ⟨div_pos a.1 h, (div_lt_one h).mpr a.2⟩

def ratio {r δ : ℝ} (a : r ∈ Ioo (0:ℝ) δ) : Amplitude :=
  ⟨r/δ,(ratio_amp a).1,(ratio_amp a).2.le⟩

def secant (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) (r : ℝ) : Jet :=
  if a : r ∈ Ioo (0:ℝ) δ then V.mix (jetAt D j X (r/δ) (amp_range (ratio a))) 1 r⁻¹
  else V

@[simp] theorem secant_zero : secant D j V δ X 0 = V := by simp [secant]

theorem secant_period (p : V.Negative Jet.ground) :
    Function.Periodic (secant D j V δ X r).v (2*π) := by
  unfold secant
  split
  · exact Jet.mix_period V _ _ p.per (higher_period D j X 0 _)
  exact p.per

def excess (D : JacobiBasis 0) (j : ℕ) (δ : ℝ) (X : Space) (i : Fin 6) (z : ℝ × ℝ) :=
  if z.1 ∈ Ioo (0:ℝ) δ then z.1⁻¹*higher D j X i (z.1/δ) z.2 else 0

theorem excess_cont : ContinuousAt (excess D j δ X i) (0,x) := by
  let A := cost j*‖X‖ / δ^2
  have k : 0 ≤ A := div_nonneg (mul_nonneg (cost_pos j).le (norm_nonneg _)) (sq_nonneg _)
  have l : Tendsto (fun z : ℝ × ℝ => |z.1| * A) (𝓝 (0,x)) (𝓝 0) := by
    simpa using! ((continuous_fst.abs.mul (continuous_const (y:=A))).tendsto (0,x))
  unfold ContinuousAt
  rw [show excess D j δ X i (0,x) = 0 by simp [excess],tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ l
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,excess]
  split
  · rename_i h
    have a := h.1
    rw [abs_mul,abs_inv,abs_of_pos a]
    refine (mul_le_mul_of_nonneg_left (higher_size D j X i z.2 (ratio h)) (inv_pos.mpr a).le).trans ?_
    change z.1⁻¹ * ((z.1/δ)^2 * (cost j*‖X‖)) ≤ z.1*A
    have b := a.trans h.2
    unfold A
    apply le_of_eq
    field_simp
  rw [abs_zero]
  exact mul_nonneg (abs_nonneg _) k

end

/-! ## The nonlinear history has the exact width and energy coefficients of the ground mode -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable (V : Jet) (δ : ℝ)

variable (p : V.Negative Jet.ground)

include p in
theorem secant_directions : Directions (secant D j V δ X) := by
  constructor
  · intro r
    exact secant_period D j X r V δ p
  · intro x
    apply ((V.cv.comp continuous_snd).continuousAt.add
      (excess_cont D j X 0 x δ)).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro z
    simp only [secant,excess,Function.comp_apply,Pi.add_apply]
    split <;> simp [Jet.mix,jetAt]
  · intro x
    apply ((V.cu.comp continuous_snd).continuousAt.add
      (excess_cont D j X 1 x δ)).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro z
    simp only [secant,excess,Function.comp_apply,Pi.add_apply]
    split <;> simp [Jet.mix,jetAt]
  intro x
  apply ((V.cw.comp continuous_snd).continuousAt.add
    (excess_cont D j X 2 x δ)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  simp only [secant,excess,Function.comp_apply,Pi.add_apply]
  split <;> simp [Jet.mix,jetAt]

theorem secant_graph (a : r ∈ Ioo (0:ℝ) δ) :
    (secant D j V δ X r).graph r = history D j V δ X (clock (r/δ)) 0 := by
  have c := a.1.ne'
  have h := (a.1.trans a.2).ne'
  rw [history,cell_value,show clock (r/δ) 0 = r/δ by simp [clock]]
  funext x
  simp only [Jet.graph,secant,dif_pos a,profile,dif_pos (show |r/δ| ≤ 1 from amp_range (ratio a)),
    Jet.mix,jetAt,one_mul]
  congr 3
  field_simp

include p in
theorem secant_expansion (m : mass V.v = 1) :
    let W := secant D j V δ X
    HasDerivAt (fun r => width ((W r).angle r)) V.jump 0 ∧
    Tendsto (fun r => ((W r).bend r - stress*step)/r^2) (𝓝[>] (0:ℝ))
      (𝓝 (Jet.ground / 2)) := by
  have h := secant_directions D j X V δ p
  have e : V.energy = Jet.ground := by
    change moment V.v V.J = _
    rw [Jet.eigen_moment p.eqn,show moment V.v V.v = 1 from m,mul_one]
  simpa only [secant_zero,e] using And.intro h.width_d h.variation

end

/-! ## A geometric entry condition that passes to every global regular continuation -/

section
open Modulation
variable {W : ℝ → Jet} {r t x : ℝ}

def Ready (Z : ℝ → ℂ) : Prop :=
  ∃ A : Slice, A.Track step (fun x => (Z x).re) (fun x => (Z x).im) ∧
    A.span < π ∧ A.energy * step < barrier π

theorem Ready.inside {Z : ℝ → ℂ} (h : Ready Z) {U : ℝ → Slice} {x y : ℝ → ℝ → ℝ}
    (m : Slice.Motion U step x y)
    (a : ∀ s, x 0 s = (Z s).re) (b : ∀ s, y 0 s = (Z s).im) :
    Slice.Inside U step := by
  obtain ⟨A,t,d,l⟩ := h
  have v := m.track 0 le_rfl
  rw [funext a,funext b] at v
  obtain ⟨i,k⟩ := v.invariants t
  exact ⟨i.trans_lt d,by rw [k]; exact l⟩

theorem Ready.straightens {Z : ℝ → ℂ} (h : Ready Z) {U : ℝ → Slice} {x y : ℝ → ℝ → ℝ}
    (m : Slice.Motion U step x y) (f : Slice.free U x y)
    (a : ∀ s, x 0 s = (Z s).re) (b : ∀ s, y 0 s = (Z s).im) :
    Tendsto (fun r => (U r).energy) atTop (𝓝 0) ∧
    Tendsto (fun r => (U r).span) atTop (𝓝 0) ∧
    Tendsto (fun r => (U r).len) atTop (𝓝 step) ∧
    TendstoUniformly (fun r => (U r).tangent) (fun _ => (1:ℂ)) atTop :=
  (m.straightens f (h.inside m a b)).2

theorem Directions.ready (d : Directions W)
    (n : (W 0).energy < 0) (j : (W 0).jump < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Ready ((W r).graph r) := by
  filter_upwards [d.lower_width j,d.lower_energy n,close_interval d.regular,
    self_mem_nhdsWithin] with r h l a b
  have p := d.per r
  have u : ∀ x, 0 < (W r).along r x := a r (right_mem_Icc.mpr (show 0 < r from b).le)
  refine ⟨_,(W r).track p u,?_,?_⟩
  · rwa [Jet.slice_span]
  rwa [Jet.slice_energy]

end

/-! ## The convergent ancient branch enters the strict straightening region -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}
open Reconstruction.Fourth
variable {W : ℝ → Jet} {y : ℝ}

variable {D : JacobiBasis 0} {j : ℕ} {X : Space} {B : ℝ}
  (b : Exact D j V δ X) (p : V.Negative Jet.ground)

include p in
theorem ready_clock (D : JacobiBasis 0) (j : ℕ) (X : Space)
    (n : V.jump < 0) (k : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Ready (history D j V δ X (clock r) 0) := by
  have e := secant_directions D j X V δ p
  have u := e.ready (by rw [secant_zero]; exact p.energy) (by rwa [secant_zero])
  have h : Tendsto (fun r : ℝ => r*δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const δ
    filter_upwards [self_mem_nhdsWithin] with r a
    exact mul_pos a k
  filter_upwards [h.eventually u,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r z l q
  have a : r*δ ∈ Ioo (0:ℝ) δ := ⟨mul_pos l k,mul_lt_of_lt_one_left k q⟩
  rwa [secant_graph D j X _ V δ a,mul_div_cancel_right₀ _ k.ne'] at z

theorem ancient_ready (j : ℕ) :
    ∃ (D : JacobiBasis 0) (V : Jet) (δ : ℝ) (X : Space),
      V.Negative Jet.ground ∧ mass V.v = 1 ∧ V.jump < 0 ∧ 0 < δ ∧ Exact D j V δ X ∧
      (∀ r ∈ Ioo (0:ℝ) 1, ∀ t ≤ (0:ℝ), CellLaw (history D j V δ X (clock r)) t) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), Ready (history D j V δ X (clock r) 0) := by
  obtain ⟨D,V,B,p,m,n,_,q⟩ := oriented_branch j
  obtain ⟨δ,⟨X,u,_⟩,k⟩ := (q.and self_mem_nhdsWithin).exists
  exact ⟨D,V,δ,X,p,m,n,k,u,fun _ a _ l => u.ancient p a l,ready_clock p D j X n k⟩

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.excess_cont
#print axioms MigrationGeometry.Carrier.Departure.secant_graph
#print axioms MigrationGeometry.Carrier.Departure.secant_expansion
#print axioms MigrationGeometry.Carrier.Departure.Ready.straightens
#print axioms MigrationGeometry.Carrier.Departure.Directions.ready
#print axioms MigrationGeometry.Carrier.Departure.ready_clock
#print axioms MigrationGeometry.Carrier.Departure.ancient_ready
