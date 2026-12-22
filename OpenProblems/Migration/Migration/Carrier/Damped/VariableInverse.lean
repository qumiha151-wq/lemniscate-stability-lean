import Migration.Carrier.Damped.ContractingResidual

/-! # A sharp-scale solution map for general positive smooth periodic coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage

variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g H)


variable (z : Cap N j (c^k) (1/4)) (s : 4*budget K k ≤ L)

abbrev Action (a b : ℝ) := Wiener.Field a b → Wiener.Field a b

structure Inverse (l : a ≤ b) (N : ℤ) (j : ℕ) (d L : ℝ) (c : Wiener.Field a b)
    (T : Action a b) (B : ℝ) : Prop where
  exact : ∀ {f M}, Cap N j f M → Solves l d L c f (T f)
  bound : ∀ {f M}, Cap N j f M → Gains N j L (T f) (B*M)
  difference : ∀ {f g M H D}, Cap N j f M → Cap N j g H → Cap N j (f-g) D →
    Gains N j L (T f - T g) (B*D)

include h n hd bL z s
theorem source_selector :
    ∃ F : Action a b, ∀ {f M}, Cap N j f M →
      Cap N j (F f) (2*M) ∧ F f - residualMap l N d L c w k (F f) = f := by
  have r (f : Wiener.Field a b) :
      ∃ u, ∀ {M}, Cap N j f M →
        Cap N j u (2*M) ∧ u - residualMap l N d L c w k u = f := by
    by_cases y : ∃ A, Cap N j f A
    · obtain ⟨A,o⟩ := y
      obtain ⟨u,t,e⟩ := exact_forcing h n hd bL z s o
      refine ⟨u,fun {_} g => ⟨cap_absorb n g t ?_,e⟩⟩
      intro D x
      have u₀ : u - f = residualMap l N d L c w k u := by rw [← e,sub_sub_cancel]
      rw [u₀]
      exact trial_estimate h n hd bL x k z s
    exact ⟨0,fun {M} p => (y ⟨M,p⟩).elim⟩
  choose F y using r
  exact ⟨F,fun {f _} p => y f p⟩

theorem normalized_inverse :
    ∃ T : Action a b, Inverse l N j d L (1-c) T (2*budget K k) := by
  obtain ⟨F,o⟩ := source_selector h n hd bL z s
  refine ⟨fun f => (trial l N d L c w k (F f)).value,?_,?_,?_⟩
  · intro f M p
    have x := trial_equation h n hd bL (o p).1 k
    rwa [(o p).2] at x
  · intro f M p
    rw [show 2*budget K k*M = budget K k*(2*M) by ring]
    exact (trial_spec h n hd bL (o p).1 k).2.derivatives
  intro f g M H D p q t
  have q₀ := forcing_difference h n hd bL z s (o p).1 (o q).1 (D:=D)
  rw [(o p).2,(o q).2] at q₀
  have r := (trial_spec h n hd bL (q₀ t) k).2.derivatives
  rw [trial_sub h n hd bL (o p).1 (o q).1] at r
  rw [show 2*budget K k*D = budget K k*(2*D) by ring]
  exact r

end

/-! ## Removing normalization and keeping a tunable damping parameter -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage


variable {S : ℝ} {α : Site → ℝ} {T : Action a b} {μ : ℝ}

def damped (μ : ℝ) (u : Wiener.Field a b) := (μ:ℂ) • u

structure LinearSolve (l : a ≤ b) (N : ℤ) (j : ℕ) (L μ : ℝ) (c : Wiener.Field a b)
    (T : Action a b) (B : ℝ) : Prop where
  regular : ∀ {f M}, Cap N j f M → Classical 4 (T f)
  initial : ∀ {f M}, Cap N j f M → Vanishes l (T f)
  equation : ∀ {f M}, Cap N j f M → Time l (T f) (f-damped μ (T f)-c*jet 4 (T f))
  bound : ∀ {f M}, Cap N j f M → Gains N j L (T f) (B*M)
  difference : ∀ {f g M H D}, Cap N j f M → Cap N j g H → Cap N j (f-g) D →
    Gains N j L (T f - T g) (B*D)

theorem scale_source (h : 0 < d) (p : Cap N j f M) :
    Cap N j ((d:ℂ)⁻¹ • f) (d⁻¹*M) := by
  have t := p.smul (d:ℂ)⁻¹
  rwa [norm_inv,Complex.norm_of_nonneg h.le] at t

theorem Inverse.physical (h : 0 < d)
    (z : Inverse l N j d L ((d:ℂ)⁻¹ • c) T B) :
    LinearSolve l N j L (d*L^4) c (fun f => T ((d:ℂ)⁻¹ • f)) (B*d⁻¹) := by
  constructor
  · exact fun {_ _} p => (z.exact (scale_source h p)).regular
  · exact fun {_ _} p => (z.exact (scale_source h p)).initial
  · intro f M p
    have r := (z.exact (scale_source h p)).equation
    convert r using 1
    funext y
    have d₀ : (d:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [damped,weighted,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
      Complex.ofReal_mul,smul_eq_mul]
    field_simp
  · intro f M p
    rw [mul_assoc]
    exact z.bound (scale_source h p)
  intro f g M H D p q t
  have u := scale_source h t
  rw [smul_sub] at u
  rw [mul_assoc]
  exact z.difference (scale_source h p) (scale_source h q) u

end

/-! ## A single choice of constants for all subintervals and all positive periods -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage


variable {S : ℝ} {α : Site → ℝ} {T : Action a b} {μ : ℝ}


open Release
variable {γ : ℝ → ℂ} {Z : ℝ → ℝ → ℂ}

/-- The estimates are independent of the period, the time interval, and the
damping scale once the latter is above the fixed threshold. -/
def UniformInverse (S : ℝ) (j : ℕ) (α : Site → ℝ) : Prop :=
  ∃ d B R, 0 < d ∧ 0 ≤ B ∧ 1 ≤ R ∧ ∀ L ≥ R, ∀ {a b : ℝ} (l : a ≤ b),
    Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      ∃ T, LinearSolve l N j L (d*L^4) (material α N) T B

theorem variable_inverse (h : Smooth α) (v : ∀ q : Site, q.1 ∈ Icc 0 S → 0 < α q)
    (j : ℕ) : UniformInverse S j α := by
  obtain ⟨d,K,k,p,z,_,y⟩ := common_coefficients h v j
  have x := budget_nn z k
  refine ⟨d,2*budget K k*d⁻¹,max 1 (4*budget K k),p,by positivity,le_max_left _ _,?_⟩
  intro L i a b l s N n
  obtain ⟨c,w,e,m,t⟩ := y l s n
  obtain ⟨T,o⟩ := normalized_inverse m n p ((le_max_left _ _).trans i) t
    ((le_max_right _ _).trans i)
  rw [e] at o
  exact ⟨_,o.physical p⟩

def principalSpeed (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (p : Site) :=
  speedScale (localSlope γ Z p)

theorem comparison_inverse (h : Phase γ) (w : Forward Z) (S : ℝ) (j : ℕ) :
    UniformInverse S j (principalSpeed γ Z) :=
  variable_inverse (leading_smooth h w)
    (fun _ v => speedScale_pos (localSlope_ne h w v.1)) j

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.normalized_inverse
#print axioms MigrationGeometry.Carrier.Damped.Inverse.physical
#print axioms MigrationGeometry.Carrier.Damped.variable_inverse
#print axioms MigrationGeometry.Carrier.Damped.comparison_inverse
