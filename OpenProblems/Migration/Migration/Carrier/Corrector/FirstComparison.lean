import Migration.Carrier.Corrector.ComparedMotion

/-! # Actual microscopic continuation from the selected terminal slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {Z : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {X : Sequence} (h : Phase γ) (w : Forward Z) (p : Input γ Z S j X)

def modeGauge (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (N : ℤ) (v : Cylinder a b) :=
  tangential γ Z N v.1 v.2
def measured (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (X : Sequence) (S : ℝ) (N : ℤ) :=
  base (X N) (modeGauge (a:=0) (b:=S) γ Z N)

theorem tracked {A B : Sequence} (t : Tracks S j A B) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ N : ℤ in atTop, Cap N j (fieldOf (t₀:=0) (t₁:=S) A N) K := by
  obtain ⟨K,z,g⟩ := t
  exact ⟨K,z,g.mono (fun _ v => (v Subset.rfl).1)⟩

include h w p
theorem measured_bound :
    ∃ K, 1 ≤ K ∧ ∀ᶠ N : ℤ in atTop, Bounded N j (measured γ Z X S N) K := by
  obtain ⟨k₁,h₁,r₁⟩ := tracked (p.data 0)
  obtain ⟨k₂,h₂,r₂⟩ := tracked (p.data 1)
  obtain ⟨k₃,h₃,r₃⟩ := tracked (p.data 2)
  obtain ⟨k₄,h₄,r₄⟩ := tracked (p.data 3)
  obtain ⟨k₅,h₅,r₅⟩ := tracked (p.data.reciprocal h w)
  obtain ⟨k₆,h₆,r₆⟩ := tangential_bounded h w S j
  obtain ⟨m,C,d,_,e⟩ := p.regular
  let K := 1+k₁+k₂+k₃+k₄+k₅+k₆
  have x : 1 ≤ K := by unfold K; linarith
  refine ⟨K,x,?_⟩
  filter_upwards [r₁,r₂,r₃,r₄,r₅,e,eventually_gt_atTop (0:ℤ)] with N u v b c t l n
  refine ⟨x,u.enlarge (by unfold K; linarith),t.enlarge (by unfold K; linarith),?_,
    v.enlarge (by unfold K; linarith),b.enlarge (by unfold K; linarith),
    c.enlarge (by unfold K; linarith),?_,(Wiener.Bound.zero N j _).enlarge (zero_le_one.trans x)⟩
  · funext y
    exact mul_inv_cancel₀ (norm_pos_iff.mp (d.trans_le (l.speed _ y.1.property y.2)))
  exact (r₆ (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n).enlarge (by unfold K; linarith)

end

/-! ## Simultaneous control of the forcing and ellipticity discrepancies -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {Z : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {X : Sequence} (h : Phase γ) (w : Forward Z) (p : Input γ Z S j X)


include p
theorem measured_errors :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop,
      Cap N j (original (velocity (X N)) (measured γ Z X S N)) (C*(N:ℝ)⁻¹) ∧
      Cap N j (coeff (measured γ Z X S N) - material (principalSpeed γ Z) N)
        (C*(N:ℝ)⁻¹) := by
  obtain ⟨F,f,u⟩ := p.vector
  obtain ⟨P,q,z⟩ := p.leading
  obtain ⟨m,K,d,_,v⟩ := p.regular
  refine ⟨F+P,add_nonneg f q,?_⟩
  filter_upwards [u,z,v,eventually_gt_atTop (0:ℤ)] with N t y c n
  have e : original (velocity (X N)) (measured γ Z X S N) =
      fieldOf (vectorError γ Z (measure X)) N := by
    funext r
    exact measured_free (G:=modeGauge γ Z N) r
      (norm_pos_iff.mp (d.trans_le (c.speed _ r.1.property r.2)))
  rw [e]
  have l : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have s : Icc 0 S ⊆ Icc 0 S := Subset.rfl
  exact ⟨(t s).enlarge (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right q) l),
    (y s).enlarge (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left f) l)⟩

theorem slab_ready :
    ∀ᶠ N : ℤ in atTop,
      (∀ t ∈ Ioo 0 S, ∀ x, DifferentiableAt ℝ (fun s => X N s x) t) ∧
      (∀ t ∈ Icc 0 S, ContDiff ℝ (↑(j+4:ℕ)) (X N t)) ∧
      ∀ t ∈ Icc 0 S, Function.Periodic (X N t) ((N:ℝ)*(2*π)) := by
  obtain ⟨m,K,_,_,v⟩ := p.regular
  filter_upwards [v] with N r
  exact ⟨fun _ i x => (r.time _ (Ioo_subset_Icc_self i) x).differentiableAt,
    fun t h => by rw [show j+4=j+3+1 by omega,Nat.cast_succ]; exact r.space t h,r.closed⟩

end

/-! ## The first microscopic comparison in the free and penalized laws -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {Z : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {X : Sequence} (h : Phase γ) (w : Forward Z) (p : Input γ Z S j X)


include h w p
theorem microscopic_comparison (l : 0 ≤ S) :
    ∃ C D η, 0 ≤ C ∧ 0 ≤ D ∧ 0 < η ∧
    ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
      ∃ Y, Compared 0 S N j κ (X N) Y (C*(N:ℝ)⁻¹+D*|κ|) := by
  obtain ⟨K,k,y⟩ := measured_bound h w p
  obtain ⟨B,o,u⟩ := measured_errors p
  obtain ⟨δ,H,g,m,z⟩ := uniform_correction (comparison_inverse h w S j) k
  have a : 0 < K := zero_lt_one.trans_le k
  let η := min 1 (δ/(2*K^3))
  refine ⟨H*B,H*K^3,η,by positivity,by positivity,by unfold η; positivity,?_⟩
  filter_upwards [slab_ready p,y,u,Orbit.eventually_small B g,eventually_gt_atTop (0:ℤ)]
    with N r d e t n κ v
  have q : |κ| * (2*K^3) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (v.trans (min_le_right _ _))
  have e₀ : Cap N j (coeff (measured γ Z X S N)-material (principalSpeed γ Z) N) δ :=
    e.2.enlarge (by linarith)
  have h₀ : B*(N:ℝ)⁻¹+|κ| * K^3 ≤ δ := by linarith
  rw [show H*B*(N:ℝ)⁻¹+H*K^3*|κ| = H*(B*(N:ℝ)⁻¹+|κ| * K^3) by ring]
  exact compare_penalty r.1 z n Subset.rfl r.2.1 r.2.2 d e₀ e.1 l (v.trans (min_le_left _ _)) h₀

theorem microscopic_free (l : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop,
      ∃ Y, Compared 0 S N j 0 (X N) Y (C*(N:ℝ)⁻¹) := by
  obtain ⟨C,D,η,u,_,y,d⟩ := microscopic_comparison h w p l
  refine ⟨C,u,?_⟩
  filter_upwards [d] with N v
  simpa using v 0 (by simpa using y.le)

end

/-! ## A true evolution from the endpoint of the selected long history -/

section
open Comparison Terminal Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} {D : Branch}
variable {X₀ X U : Sequence}

variable {Z : ℝ → ℝ → ℂ}


variable (v : Linked D W r (j+3) X₀ X U F G) (w : Forward Z) (l : Z 0 = D.trajectory r 0)

variable {S : ℝ}

def ExtendsFrom (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (X : Sequence) (j : ℕ) : Prop :=
  ∀ S : ℝ, 0 ≤ S → ∃ C H η, 0 ≤ C ∧ 0 ≤ H ∧ 0 < η ∧
    ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
      ∃ Y, Y 0 = X N 0 ∧ Compared 0 S N j κ
        (shifted γ Z (remainder γ Z X) N) Y (C*(N:ℝ)⁻¹+H*|κ|)

include v w l
theorem extend_linked (p : 1 ≤ j) : ExtendsFrom (Y 0) Z X j := by
  intro S h
  have a := (v.inputs w l p S).2.2
  obtain ⟨C,H,η,g,b,c,u⟩ := microscopic_comparison (terminal_phase W) w a.1 h
  refine ⟨C,H,η,g,b,c,?_⟩
  filter_upwards [u] with N r κ k
  obtain ⟨Y,d⟩ := r κ k
  exact ⟨Y,d.initial.trans (a.2 N),d⟩

omit v w l
theorem first_comparison {ε : ℝ} (s : 0 < ε) (c : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (b : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (a : PhaseSimple Y A 0) :
    ∃ (W : Background Y A 0) (D : Branch) (F G κ : ℝ),
      0 < F ∧ 0 ≤ G ∧ 0 < κ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      D.Matches d ∧ ∃ X₀ X U, Linked D W (D.cut d) 9 X₀ X U F G ∧
        SimplePhase (positivePart X) A 0 κ ∧
        (∀ t ∈ Ioo A 0,
          (∀ᶠ n : ℕ in atTop, Gap.Embedded (Orbit.reduced (positivePart X) t n)) ∧
          Tendsto (fun n => Repeat.length (Orbit.reduced (positivePart X) t n)) atTop
            (𝓝 (Repeat.length (Y t)/drift))) ∧
        ∀ Z, Forward Z → Z 0 = D.trajectory (D.cut d) 0 → ExtendsFrom (Y 0) Z X 6 := by
  obtain ⟨W,D,F,G,κ,x,y,z,u⟩ := realized_input s c h b m a
  refine ⟨W,D,F,G,κ,x,y,z,?_⟩
  filter_upwards [u] with d e
  obtain ⟨q,X₀,X,U,p,f,g,_⟩ := e
  exact ⟨q,X₀,X,U,p,f,g,fun _ w l => extend_linked (j:=6) p w l (by decide)⟩

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.measured_bound
#print axioms MigrationGeometry.Carrier.Corrector.measured_errors
#print axioms MigrationGeometry.Carrier.Corrector.microscopic_comparison
#print axioms MigrationGeometry.Carrier.Corrector.microscopic_free
#print axioms MigrationGeometry.Carrier.Corrector.extend_linked
#print axioms MigrationGeometry.Carrier.Corrector.first_comparison
