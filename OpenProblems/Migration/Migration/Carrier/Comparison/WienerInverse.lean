import Migration.Carrier.Comparison.ReferenceJets

/-! # Contractions and quantitative inversion in weighted physical fields -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Assembly
abbrev Code (a b : ℝ) := Assembly.Space (Paths a b)

variable {u v₀ : Code t₀ t₁} {f r : Wiener.Field t₀ t₁}


def render (N : ℤ) (j : ℕ) (u : Code t₀ t₁) : Wiener.Field t₀ t₁ :=
  view N (Assembly.read (LongPeriod.weight N) j u)

theorem render_sub (N : ℤ) (j : ℕ) (u v : Code t₀ t₁) :
    render N j (u-v) = render N j u - render N j v := by
  rw [render,Assembly.read_sub]
  exact view_sub (read_spec (LongPeriod.long_weight N) j u).1
    (read_spec (LongPeriod.long_weight N) j v).1

theorem render_cap (N : ℤ) (j : ℕ) (u : Code t₀ t₁) :
    Cap N j (render N j u) ‖u‖ := by
  obtain ⟨k,r⟩ := read_spec (LongPeriod.long_weight N) j u
  exact ⟨_,k,rfl,r.le⟩

theorem cap_norm (n : 0 < N) (v : Cap N j (render N j u) M) : ‖u‖ ≤ M := by
  obtain ⟨k,r⟩ := read_spec (LongPeriod.long_weight N) j u
  exact r.symm.trans_le (v.read n k)

theorem cap_onto (n : 0 < N) (c : Cap N j f M) :
    ∃ u : Code t₀ t₁, render N j u = f ∧ ‖u‖ ≤ M := by
  obtain ⟨p,s,e,t⟩ := c
  obtain ⟨u,k⟩ := pack_exists (LongPeriod.long_weight N) s
  have v : render N j u = f := by rw [render,k,e]
  exact ⟨u,v,cap_norm (j:=j) n (by rw [v]; exact ⟨p,s,e,t⟩)⟩

end

/-! ## Contraction in the physical Wiener ball -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Assembly

variable {u v₀ : Code t₀ t₁} {f r : Wiener.Field t₀ t₁}

variable {F : Wiener.Field t₀ t₁ → Wiener.Field t₀ t₁}

def Contracts (N : ℤ) (j : ℕ) (F : Wiener.Field t₀ t₁ → Wiener.Field t₀ t₁)
    (M : ℝ) : Prop :=
  ∀ {f g d}, Cap N j f M → Cap N j g M → Cap N j (f-g) d → Cap N j (F f-F g) (d/2)

theorem Contracts.solve (n : 0 < N) (s : Contracts N j F M) (o : Cap N j (F 0) (M/2)) :
    ∃ f, Cap N j f M ∧ F f = f := by
  have m : 0 ≤ M := by linarith [o.nn]
  have grow {f} (h : Cap N j f M) : Cap N j (F f) M := by
    have z : Cap N j (0 : Wiener.Field t₀ t₁) M :=
      (Wiener.Bound.zero _ _ _).enlarge m
    have e := (s h z (d:=M) (by simpa only [sub_zero])).add o
    rwa [sub_add_cancel,add_halves] at e
  let B := Metric.closedBall (0 : Code t₀ t₁) M
  have : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty B := ⟨⟨0,Metric.mem_closedBall_self m⟩⟩
  let V (x : B) := render N j x.val
  have h (x : B) : Cap N j (V x) M :=
    (render_cap N j x.val).enlarge (by simpa using Metric.mem_closedBall.mp x.property)
  have g (x : B) : ∃ y : B, V y = F (V x) := by
    obtain ⟨y,e,w⟩ := cap_onto n (grow (h x))
    exact ⟨⟨y,Metric.mem_closedBall.mpr (by simpa using w)⟩,e⟩
  choose G e using g
  have k : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have p := render_cap N j (x.val-y.val)
    rw [render_sub] at p
    have r : Cap N j (V (G x) - V (G y)) (‖x.val-y.val‖/2) := by
      rw [e,e]; exact s (h x) (h y) p
    unfold V at r
    rw [← render_sub] at r
    change dist (G x).val (G y).val ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    push_cast
    linarith [cap_norm n r]
  let x := ContractingWith.fixedPoint G k
  have b : G x = x := k.fixedPoint_isFixedPt
  exact ⟨V x,h x,(e x).symm.trans (congrArg V b)⟩

end

/-! ## Inverting a small perturbation with a quantitative bound -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Assembly

variable {u v₀ : Code t₀ t₁} {f r : Wiener.Field t₀ t₁}

variable {F : Wiener.Field t₀ t₁ → Wiener.Field t₀ t₁}

variable {g₁ f₁ : Wiener.Field t₀ t₁}

theorem cap_geometric (n : 0 < N) (h : Cap N j f (1/2)) :
    Cap N j (1-f)⁻¹ 2 ∧ (1-f) * (1-f)⁻¹ = 1 := by
  let T (x : Wiener.Field t₀ t₁) := 1+f*x
  have c : Contracts N j T 2 := by
    intro u v d _ _ t
    rw [show T u - T v = f*(u-v) by simp [T,mul_sub]]
    exact (h.mul t).enlarge (by linarith)
  have e : Cap N j (T 0) (2/2) := by simpa [T] using
    (Wiener.Bound.one (a:=t₀) (b:=t₁) N j)
  obtain ⟨v,b,w⟩ := c.solve n e
  have z : (1-f)*v = 1 := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add]
    exact w.symm
  have i : v = (1-f)⁻¹ := by
    funext p
    exact (inv_eq_of_mul_eq_one_right (congrFun z p)).symm
  rwa [← i,and_iff_right b]

theorem cap_perturb (n : 0 < N) (h : Cap N j r K) (eq : r*f = 1)
    (d : Cap N j (g₁-f) δ) (t : K*δ ≤ 1/2) :
    Cap N j g₁⁻¹ (2*K) ∧ g₁*g₁⁻¹ = 1 := by
  have v : Cap N j (1-r*g₁) (1/2) := by
    rw [show 1-r*g₁ = -(r*(g₁-f)) by rw [mul_sub,eq,neg_sub]]
    exact (h.mul d).neg.enlarge t
  obtain ⟨b,e⟩ := cap_geometric n v
  rw [sub_sub_cancel] at b e
  have c : g₁*((r*g₁)⁻¹*r) = 1 := by rw [← e]; ring
  have i : (r*g₁)⁻¹*r = g₁⁻¹ := by
    funext p
    exact (inv_eq_of_mul_eq_one_right (congrFun c p)).symm
  rw [← i]
  exact ⟨b.mul h,c⟩

end

/-! ## Two moving denominators and a common reciprocal bound -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Assembly

variable {u v₀ : Code t₀ t₁} {f r : Wiener.Field t₀ t₁}

variable {F : Wiener.Field t₀ t₁ → Wiener.Field t₀ t₁}

variable {u₁ v₁ : Wiener.Field t₀ t₁}

theorem cap_difference (a : Cap N j u₁⁻¹ K) (b : Cap N j v₁⁻¹ M)
    (u : u₁*u₁⁻¹ = 1) (v : v₁*v₁⁻¹ = 1) (s : Cap N j (u₁-v₁) δ) :
    Cap N j (u₁⁻¹-v₁⁻¹) (K*M*δ) := by
  have e : u₁⁻¹-v₁⁻¹ = -(u₁⁻¹*v₁⁻¹*(u₁-v₁)) := by
    calc
      _ = u₁⁻¹*(v₁*v₁⁻¹) - v₁⁻¹*(u₁*u₁⁻¹) := by rw [v,u,mul_one,mul_one]
      _ = _ := by ring
  rw [e]
  exact ((a.mul b).mul s).neg

theorem nearby_inverses (n : 0 < N) (h : Cap N j f⁻¹ K) (i : f*f⁻¹ = 1)
    (a : Cap N j (u₁-f) δ) (b : Cap N j (v₁-f) δ) (p : K*δ ≤ 1/2)
    (s : Cap N j (u₁-v₁) M) : Cap N j (u₁⁻¹-v₁⁻¹) (4*K^2*M) := by
  rw [mul_comm] at i
  obtain ⟨c,e⟩ := cap_perturb n h i a p
  obtain ⟨d,l⟩ := cap_perturb n h i b p
  rw [show 4*K^2 = 2*K*(2*K) by ring]
  exact cap_difference c d e l s

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.render_cap
#print axioms MigrationGeometry.Carrier.Comparison.cap_onto
#print axioms MigrationGeometry.Carrier.Comparison.Contracts.solve
#print axioms MigrationGeometry.Carrier.Comparison.cap_geometric
#print axioms MigrationGeometry.Carrier.Comparison.cap_perturb
#print axioms MigrationGeometry.Carrier.Comparison.cap_difference
#print axioms MigrationGeometry.Carrier.Comparison.nearby_inverses
