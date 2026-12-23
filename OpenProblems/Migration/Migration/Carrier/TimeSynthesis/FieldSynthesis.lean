import Migration.Carrier.TimeSynthesis.JointSynthesis

/-! # Joint spectral realization of the full and reduced moving inverses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}

theorem frequency_cont : Continuous frequency := by unfold frequency; fun_prop

@[simp] theorem frequency_line (ξ : ℝ) : (frequency ξ).re = 1/2 := by
  norm_num [frequency]

@[simp] theorem frequency_axis (ξ : ℝ) : (frequency ξ).im = ξ := by
  norm_num [frequency]

theorem Thin.on_line (t : Thin N w) (ξ : ℝ) : Thin N (frequency ξ) :=
  ⟨t.one,t.small,frequency_line ξ⟩

theorem Thin.on_radius (t : Thin N w) (r : δ ∈ Icc (lower N) (upper N)) :
    Continuous (fun ξ => MovingDensity.inverse δ (frequency ξ)) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have y : Continuous (fun η => ((δ:ℂ),frequency η)) :=
    continuous_const.prodMk frequency_cont
  exact ((t.on_line ξ).params r).smooth.continuousAt.comp (f:=fun η => ((δ:ℂ),frequency η))
    y.continuousAt

theorem drop_cont : Continuous dropHeight := by
  unfold dropHeight
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  by_cases e : i = Row.G
  · simp only [if_pos e]
    exact continuous_const
  simp only [if_neg e]
  exact (continuous_apply i).comp continuous_subtype_val

structure Lines (D : ℝ → Split) (X : ℝ → ℝ) : Prop where
  pole : Continuous (fun η => (D η).pole)
  flat : Continuous (fun η => (D η).flat)
  ramp : Continuous (fun η => (D η).ramp)
  five : ∀ η, (D η).Five (μ η) (X η)

namespace Lines

variable (h : Lines D X)
include h

theorem full_data (δ : ℝ) : Continuous (fun η => (D η).load δ) :=
  (((weight δ).inverse.continuous.comp h.pole).add h.flat).add
    ((weight δ).continuous.comp h.ramp)

theorem low_data : Continuous (fun η => (D η).low) :=
  drop_cont.comp (h.flat.add ((weight 0).continuous.comp h.ramp))

theorem full_state (t : Thin N w) (r : δ ∈ Icc (lower N) (upper N)) :
    Continuous (fun η => all (D η) (frequency η) δ) :=
  (t.on_radius r).clm_apply (h.full_data _)

theorem low_state (t : Thin N w) (r : δ ∈ Icc (lower N) (upper N)) :
    Continuous (fun η => reduced (D η) (frequency η) δ) :=
  (t.on_radius r).clm_apply h.low_data

end Lines

end

/-! ## Evaluation of the continuously varying inverse in the common spatial space -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}

theorem eval_state {s : ℝ → State} (h : Continuous s) (i : Slot) :
    Continuous (fun p : ℝ × ℝ => (s p.1).val i p.2) := by
  have y : Continuous (fun η => (s η).val i) := (continuous_apply i).comp h.subtype_val
  exact (y.comp continuous_fst).eval continuous_snd

theorem eval_data {s : ℝ → Data} (h : Continuous s) (i : Row) :
    Continuous (fun p : ℝ × ℝ => (s p.1).val i p.2) := by
  have y : Continuous (fun η => (s η).val i) := (continuous_apply i).comp h.subtype_val
  exact (y.comp continuous_fst).eval continuous_snd

theorem μ_continuous : Continuous μ := by unfold μ; fun_prop

theorem radius_cont (δ : ℝ) : Continuous (R δ) := by unfold R; fun_prop

theorem radius_positive (e : 0<δ) (x : ℝ) : 0<R δ x :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) e

theorem observe_joint {s : ℝ → State} (h : Continuous s) (a : 0<δ) (i : Field) :
    Continuous (fun p : ℝ × ℝ => observe (μ p.1) p.2 δ (s p.1) i) := by
  have y : Continuous (fun p : ℝ × ℝ => (μ p.1:ℂ)) :=
    Complex.continuous_ofReal.comp (μ_continuous.comp continuous_fst)
  have m : Continuous (fun p : ℝ × ℝ => (R δ p.2:ℂ)) :=
    Complex.continuous_ofReal.comp ((radius_cont _).comp continuous_snd)
  have z : Continuous (fun p : ℝ × ℝ => (↑(W δ (μ p.1) .J p.2):ℂ)⁻¹) := by
    apply Continuous.inv₀
    · simp only [W,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
      exact continuous_const.add (y.mul m)
    intro p
    rw [Complex.ofReal_ne_zero,W]
    have := radius_positive a p.2
    have := μ_pos p.1
    positivity
  cases i
  · exact y.mul (eval_state h _)
  · exact eval_state h _
  · exact (m.mul z).mul (eval_state h _)
  · exact m.mul (eval_state h _)
  · exact z.mul (eval_state h _)
  · have b : Continuous (fun p : ℝ × ℝ => (s p.1).val .b 0) :=
      (eval_state h .b).comp (continuous_fst.prodMk continuous_const)
    exact (Complex.continuous_ofReal.comp ((continuous_const.div
      (μ_continuous.comp continuous_fst) (fun _ => (μ_pos _).ne')).add continuous_const)).mul b
  · exact ((m.mul m).mul z).mul (eval_state h _)

end

/-! ## Spectral output for spatially uniform symbol estimates -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

structure Slices (N A S : ℝ) (X : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℂ) : Prop where
  cont : ∀ x ∈ Icc (lower N) (upper N), Continuous (fun p : ℝ × ℝ => G p.1 p.2 x)
  bound : ∀ η q, Admits N (A*X η) S (G η q)
  size : 0≤A
  scale : 1≤S

def spectrum (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (ξ q : ℝ) :=
  sweep d l (fun η => G η q) ξ

structure Swept (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ)
    (A : ℝ) (X : ℝ → ℝ) : Prop where
  joint : Continuous (Function.uncurry (spectrum d l G))
  bound : ∀ ξ q, ‖spectrum d l G ξ q‖ ≤ A * X ξ
  integrable : ∀ q, Integrable (fun ξ => spectrum d l G ξ q)
  exact_at : ∀ t q, TimeFourier.inverse (fun ξ => spectrum d l G ξ q) t =
    TimeFourier.inverse (fun η => G η q (d t)) t

namespace Slices

theorem cont_at (h : Slices N A S X G) (q : ℝ) (δ : ℝ) (r : δ ∈ Icc (lower N) (upper N)) :
    Continuous (fun η => G η q δ) := by
  have y : Continuous (fun η : ℝ => (η,q)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (h.cont _ r).comp y

theorem combine (h : Slices N A S X G) (n : 2≤N) (r : 49≤J)
    (v : Parameters.Control J N B c d l) (e : ∀ η, X η≤1) (a : Integrable X)
    (Y : ℝ → ℝ) (f : ∀ ξ q, ‖spectrum d l G ξ q‖ ≤ L*Y ξ) :
    Swept d l G L Y := by
  have z (q : ℝ) := sweep_formula n r v h.scale (fun η => h.bound η q) h.size e (h.cont_at q) a
  exact ⟨sweep_joint (by linarith) (by omega) v h.scale h.bound h.size e h.cont a,
    f,fun q => (z q).2.1,fun t q => (z q).2.2 t⟩

theorem base (h : Slices N A S (envelope k N) G) (n : 2≤N) (r : k+48≤J)
    (v : Parameters.Control J N B c d l) (a : 1≤k) :
    Swept d l G (cost J k N B c A S) (envelope k N) := by
  apply h.combine n (by omega) v (envelope_one _ _) (envelope_integrable n a)
  intro ξ q
  simp only [← TimeAlgebra.weight_zero]
  apply sweep_estimate n r v h.scale _ h.size (h.cont_at q) a (by omega) ξ
  simpa only [TimeAlgebra.weight_zero] using fun η => h.bound η q

end Slices

end

/-! ## The two actual inverses and all seven normalized fields after temporal synthesis -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

def field (op : Split → ℂ → ℝ → State) (D : ℝ → Split) (i : Field) (η q δ : ℝ) :=
  observe (μ η) q δ (op (D η) (frequency η) δ) i

theorem Lines.slices (h : Lines D (fun η => K*X η)) (p : 0≤K) (t : Thin N w)
    (i : Field) :
    Slices N (ceiling N*K) (budget N) X (field all D i) ∧
    Slices N (ceiling N*K) (budget N) X (field reduced D i) := by
  have e := mul_nonneg (zero_le_one.trans t.ceilings.1) p
  have b (η q : ℝ) := fields (t.on_line η) (h.five η) (μ_pos η)
    (by rw [frequency_axis,μ_sq]) q i
  constructor
  · refine ⟨fun δ r => observe_joint (h.full_state t r) (t.params r).pos i,?_,e,t.ceilings.2⟩
    intro η q
    rw [mul_assoc]
    exact (b η q).1
  refine ⟨fun δ r => observe_joint (h.low_state t r) (t.params r).pos i,?_,e,t.ceilings.2⟩
  intro η q
  rw [mul_assoc]
  exact (b η q).2

theorem Lines.swept (h : Lines D (fun η => K*envelope k N η)) (p : 0≤K) (t : Thin N w)
    (n : 2≤N) (r : k+48≤J) (v : Parameters.Control J N B c d l) (a : 1≤k) (i : Field) :
    let M := cost J k N B c (ceiling N*K) (budget N)
    Swept d l (field all D i) M (envelope k N) ∧
    Swept d l (field reduced D i) M (envelope k N) := by
  obtain ⟨f,z⟩ := h.slices p t i
  exact ⟨f.base n r v a,z.base n r v a⟩

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.Thin.on_radius
#print axioms MigrationGeometry.Carrier.TimeSynthesis.drop_cont
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.full_state
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.low_state
#print axioms MigrationGeometry.Carrier.TimeSynthesis.eval_state
#print axioms MigrationGeometry.Carrier.TimeSynthesis.eval_data
#print axioms MigrationGeometry.Carrier.TimeSynthesis.observe_joint
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.cont_at
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.combine
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.base
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.slices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.swept
