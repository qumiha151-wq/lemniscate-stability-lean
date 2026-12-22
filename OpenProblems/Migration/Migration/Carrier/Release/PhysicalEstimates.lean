import Migration.Carrier.Release.PhysicalDenominator

/-! # Both estimates of (12.4) for the original normalized equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

def tilt (D : Branch) (Y : ℝ → ℝ → ℂ) (q : Room) :=
  (jetFields (height D Y) q).1 * (Modulation.factor Y (cellAt q))⁻¹

include c w

theorem tilt_pattern : Pattern (Icc A B) δ (tilt D Y) := by
  have z := (height_pattern D c.base w δ).fields
  constructor
  · intro q p
    have u : cellAt q ∈ region (Icc A B) δ := ⟨p.1,p.2.2.2⟩
    have a := c.base.sample_smooth (p:=cellAt q) u.2
    have f : ContDiffAt ℝ ∞ (fun x : CellPoint => x.1) (cellAt q) := contDiffAt_id.fst
    have d := (a.value f).comp q (cell_at q)
    exact (z.reg q p).fst.mul (d.inv (c.full w u))
  · rintro ⟨⟨e,r,s,u⟩,v,x⟩
    have b : Modulation.sample Y (e,x+2*π,u,v) = Modulation.sample Y (e,x,u,v) :=
      sample_fast Y e u v x
    unfold tilt
    rw [z.fast]
    simp only [fastPeriod,Prod.mk_add_mk,add_zero,cellAt,Modulation.factor,b]
  · rintro ⟨⟨e,r,s,u⟩,v,x⟩
    have b : Modulation.sample Y (e,x,u,v+2*π) = Modulation.sample Y (e,x,u,v) :=
      w.sample_slow e x u v
    unfold tilt
    rw [z.slow]
    simp only [slowPeriod,Prod.mk_add_mk,add_zero,cellAt,Modulation.factor,b]

include g in
theorem tilt_value (p : t ∈ Icc a b) (x : ℝ) :
    let q := node (N:ℝ)⁻¹ r t x
    let H := release D Y (N:ℝ)⁻¹ r
    (fields H t x).1 * (Modulation.factor Y (cellAt q))⁻¹ = coeffTime r t * tilt D Y q := by
  intro q H
  rw [show fields H t x = _ from trace_fields (height_pattern D c.base w δ) g p x]
  simp only [tilt,Prod.smul_fst,smul_eq_mul,mul_assoc]
  rfl

theorem tilt_bound :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r → ∀ t ∈ Icc a b, ∀ x,
      let q := node (N:ℝ)⁻¹ r t x
      let H := release D Y (N:ℝ)⁻¹ r
      ‖(fields H t x).1 * (Modulation.factor Y (cellAt q))⁻¹‖ ≤ r^2*C := by
  obtain ⟨C,l,m⟩ := (tilt_pattern D w c).family.bounded (block_compact isCompact_Icc δ)
  refine ⟨C,l,?_⟩
  intro a b N r u t p x q H
  rw [show (fields H t x).1 * (Modulation.factor Y (cellAt q))⁻¹ = _ from
    tilt_value D w u c p x,norm_mul,coeffTime,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul _ (m q.1 (u.member p x) _ _) (norm_nonneg _) (sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (window_pos (u.time p)).le (window_le (u.time p)))

end

/-! ## Recovering the physical normal speed including both time endpoints -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)
variable (m : Follows Y (Icc A B)) {H : ℝ → ℝ → ℂ}

include g c w m
theorem physical_value (p : t ∈ Icc a b) (x : ℝ) (u : ContDiff ℝ ∞ (H t))
    (l : DifferentiableAt ℝ (fun s => H s x) t)
    (v : ‖(fields H t x).1 * (Modulation.factor Y (cellAt (node (N:ℝ)⁻¹ r t x)))⁻¹‖ ≤ 1/2) :
    let e := (N:ℝ)⁻¹
    let X := track Y e
    let q := node e r t x
    frame ((X+H) t) x ≠ 0 ∧
      physicalTest Y q (fields H t x) = normalized Y (X+H) e t x ∧
      physicalTest Y q 0 = normalized Y X e t x := by
  intro e X q
  have n := g.n
  have i : e ≠ 0 := by unfold e; positivity
  let z := Modulation.factor Y (cellAt q)
  have d : z ≠ 0 := c.full w (p:=cellAt q) ⟨g.scale,g.slow p⟩
  have a := c.base.track_smooth (g.slow p)
  have b : ContDiff ℝ ∞ (X t) := smooth_slice a
  have f : fields X t x = expanded Y (cellAt q) := c.base.track_fields m i (g.slow p) x
  have j : fields (X+H) t x = expanded Y (cellAt q) + fields H t x := by
    rw [fields_add b u (time_slice (a x)).differentiableAt l,f]
  have y : ‖((fields (X+H) t x).1-z)*z⁻¹‖ ≤ 1/2 := by
    rw [j,Prod.fst_add,show (expanded Y (cellAt q)).1 = z from rfl,add_sub_cancel_left]
    exact v
  have k : frame ((X+H) t) x ≠ 0 := relative_ne d y
  have a₀ : (fields X t x).1 = z := congrArg Prod.fst f
  have n₀ : frame (X t) x ≠ 0 := a₀.trans_ne d
  have b₀ : ‖((fields X t x).1-z)*z⁻¹‖ ≤ 1/2 := by simp [a₀]
  refine ⟨k,?_,?_⟩
  · unfold physicalTest
    rw [← j,raw_eq d y]
    exact Wiener.Polynomial.test_value
      (Reconstruction.Fourth.finite (b.add u) 4) k _
  unfold physicalTest
  rw [add_zero,← f,raw_eq d b₀]
  exact Wiener.Polynomial.test_value
    (Reconstruction.Fourth.finite b 4) n₀ _

end

/-! ## The two physical estimates in (12.4) for every fixed Fourier order -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)
variable (m : Follows Y (Icc A B)) {H : ℝ → ℝ → ℂ}

def defectChange (Y H : ℝ → ℝ → ℂ) (N : ℤ) : Field a b := fun y =>
  let e := (N:ℝ)⁻¹
  let X := track Y e
  ((normalized Y (X+H) e y.1 y.2 - normalized Y X e y.1 y.2 : ℝ) : ℂ)

include c w m

theorem physical_gain (j : ℕ) :
    ∃ C, 0 < C ∧ ∀ {a b N r}, Range A B a b N δ r → r^2*C ≤ 1/2 →
      let H := release D Y (N:ℝ)⁻¹ r
      (∀ t ∈ Icc a b, ∀ x, frame ((track Y (N:ℝ)⁻¹ + H) t) x ≠ 0) ∧
      Local N j (defectChange (a:=a) (b:=b) Y H N) (r^2*C*(N:ℝ)⁻¹) := by
  obtain ⟨K,l,u⟩ := tilt_bound D w c
  obtain ⟨L,v,o⟩ := tested_bound D w c (physical_smooth w c)
    (fun s p f y x => physical_zero D c.base w s p f y x) j
  refine ⟨K+L+1,by positivity,?_⟩
  intro a b N r p h H
  have d := height_pattern D c.base w δ
  have e (t : ℝ) (q : t ∈ Icc a b) (x : ℝ) :=
    physical_value (H:=H) w p c m q x (trace_smooth d p q)
      (trace_time d p q x).differentiableAt
      ((u p t q x).trans ((mul_le_mul_of_nonneg_left
        (show K ≤ K+L+1 by linarith) (sq_nonneg r)).trans h))
  have f : defectChange (a:=a) (b:=b) Y H N = tested (physicalTest Y) H N r := by
    funext y
    have a := (e y.1 y.1.property y.2).2
    simp only [defectChange,tested,a.1,a.2,Complex.ofReal_sub]
  refine ⟨fun t q x => (e t q x).1,?_⟩
  rw [f]
  have n := p.n
  exact (o p).enlarge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by positivity))

theorem physical_estimates (j : ℕ) :
    ∃ C, 0 < C ∧ ∀ {a b N r}, Range A B a b N δ r → r^2*C ≤ 1/2 →
      let H := release D Y (N:ℝ)⁻¹ r
      Orbit.Motion N a b H ∧
      (∀ t ∈ Icc a b, ∀ x, frame ((track Y (N:ℝ)⁻¹ + H) t) x ≠ 0) ∧
      Local N (j+4) (read (a:=a) (b:=b) H) (r^2*C) ∧
      Local N j (read (a:=a) (b:=b) (dt H)) (r^2*C) ∧
      Local N j (defectChange (a:=a) (b:=b) Y H N) (r^2*C*(N:ℝ)⁻¹) := by
  obtain ⟨K,l,u⟩ := release_bounds D c.base w δ j
  obtain ⟨L,v,o⟩ := physical_gain D w c m j
  refine ⟨K+L,by positivity,?_⟩
  intro a b N r p h H
  have a₁ := mul_le_mul_of_nonneg_left (show K ≤ K+L by linarith) (sq_nonneg r)
  have a₂ := mul_le_mul_of_nonneg_left (show L ≤ K+L by linarith) (sq_nonneg r)
  obtain ⟨s,f,g⟩ := u p
  obtain ⟨k,t⟩ := o p (a₂.trans h)
  have n := p.n
  exact ⟨s,k,f.enlarge a₁,g.enlarge a₁,t.enlarge (mul_le_mul_of_nonneg_right a₂ (by positivity))⟩

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.tilt_bound
#print axioms MigrationGeometry.Carrier.Release.physical_value
#print axioms MigrationGeometry.Carrier.Release.physical_gain
#print axioms MigrationGeometry.Carrier.Release.physical_estimates
