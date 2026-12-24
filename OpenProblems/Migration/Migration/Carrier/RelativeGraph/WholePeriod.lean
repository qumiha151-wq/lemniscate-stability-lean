import Migration.Carrier.RelativeGraph.HeightCoercivity

/-! # Integral and pointwise control modulo one periodic derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
variable {a b e f g h r m i j A B L x y z : ℝ}

/-- A primitive that disappears on integration around a whole period. -/
def potential (m w i r f g U V : ℝ) :=
  (1+80*m^2)*w*f*g + w*f*U - (w*(r-g)-i*f)*V

def action (a r f U R : ℝ) := a^2*(r*U+f*R)
def cost (m L : ℝ) := 256*m^2+38656*m^4+4*L+8*L^2
def edge (m L e r f g : ℝ) :=
  cost m L*e^2*(r^2+f^2) + (1/2+80*m^2)*e^2*g^2
def loss (a g h : ℝ) := a^2*(g^2+h^2)/4

variable {W I Y F G U V : ℝ → ℝ} {u v : ℝ}

/-- Only the combined third derivative minus the error flux is differentiated.
The two traces may be supplied by any regular parametrized curve. -/
theorem local_primitive (d : Local a e i j m f g A B) (l : 0≤L)
    (w : HasDerivAt W i x) (i₁ : HasDerivAt I j x)
    (r₁ : HasDerivAt Y f x) (f₁ : HasDerivAt F g x) (g₁ : HasDerivAt G h x)
    (d₁ : HasDerivAt U u x) (d₂ : HasDerivAt V v x)
    (wa : W x=a^2) (ix : I x=i) (ry : Y x=r) (ff : F x=f) (gg : G x=g)
    (eq : U x= -v+B) (z : V x=h-A) :
    ∃ D, HasDerivAt (fun s => potential m (W s) (I s) (Y s) (F s) (G s) (U s) (V s)) D x ∧
      action a r f (U x) u + L*(density a r f + |slopeDensity a i r f g|) +
        loss a g h ≤ D + cost m L*density a r f + edge m L e r f g := by
  have b := (((w.const_mul (1+80*m^2)).mul f₁).mul g₁).add ((w.mul f₁).mul d₁)
  have c := ((w.mul (r₁.sub g₁)).sub (i₁.mul f₁)).mul d₂
  refine ⟨_,b.sub c,?_⟩
  simp only [Pi.mul_apply,Pi.sub_apply,wa,ix,ry,ff,gg,z]
  have p := d.balance (r:=r) (h:=h) l
  have k := by_parts (a:=a) (i:=i) (j:=j) (h:=h) (A:=A)
    (r:=r) (f:=f) (g:=g) (x:=u) eq
  simp only [loss,action,density,slopeDensity,edge,cost,transfer,test,testSlope] at p k ⊢
  linear_combination p+k

end

/-! ## A periodic derivative and a one-dimensional pointwise bound -/

section
open intervalIntegral
variable {D G Y V P R : ℝ → ℝ} {l L c x y : ℝ}

/-- Integrate an upper bound modulo a periodic derivative, without assuming
continuity of that derivative. -/
theorem periodic_bound (h : 0≤l) (e : P l=P 0) (b : Continuous Y)
    (k : ∀ x∈Icc 0 l, ∃ v, HasDerivAt P v x ∧ Y x≤v) :
    (∫ x in (0:ℝ)..l, Y x) ≤ 0 := by
  have a : ContinuousOn P (Icc 0 l) := fun x p => by
    obtain ⟨_,d,_⟩ := k x p
    exact d.continuousAt.continuousWithinAt
  have z := integral_le_sub_of_hasDeriv_right_of_le (g':=deriv P) h a
    (fun x p => by
      obtain ⟨_,d,_⟩ := k x (Ioo_subset_Icc_self p)
      rw [d.deriv]
      exact d.hasDerivWithinAt)
    (b.integrableOn_Icc (μ:=volume))
    (fun x p => by
      obtain ⟨_,d,q⟩ := k x (Ioo_subset_Icc_self p)
      rwa [d.deriv])
  simpa only [e,sub_self] using z

theorem ordered_difference (e : x∈Icc 0 l) (p : y∈Icc 0 l) (u : x≤y)
    (d : ∀ t∈Icc 0 l, HasDerivAt D (G t) t) (v : Continuous G) :
    |D y-D x| ≤ ∫ t in (0:ℝ)..l, |G t| := by
  have q := integral_eq_sub_of_hasDerivAt (a:=x) (b:=y) (f:=D) (f':=G)
    (fun t r => d t (Icc_subset_Icc e.1 p.2 (by rwa [←uIcc_of_le u])))
    (v.intervalIntegrable _ _)
  rw [←q,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm (f:=G) (μ:=volume) u).trans
  exact integral_mono_interval e.1 u p.2 (Eventually.of_forall fun t => norm_nonneg _)
    (v.norm.intervalIntegrable _ _)

theorem unit_control (h : 1≤l) (e : x∈Icc 0 l) (u : Continuous D)
    (n : ∀ t∈Icc 0 l, 0≤D t) (d : ∀ t∈Icc 0 l, HasDerivAt D (G t) t)
    (v : Continuous G) :
    D x ≤ ∫ t in (0:ℝ)..l, D t + |G t| := by
  have p : 0≤l := zero_le_one.trans h
  let A := ∫ t in (0:ℝ)..l, |G t|
  have b (y : ℝ) (k : y∈Icc 0 l) : D x-A ≤ D y := by
    have i : |D x-D y| ≤ A := by
      rcases le_total y x with w|w
      · exact ordered_difference k e w d v
      rw [abs_sub_comm]
      exact ordered_difference e k w d v
    linarith only [le_trans (le_abs_self _) i]
  have f := intervalIntegral.integral_mono_on (μ:=volume) p (intervalIntegrable_const (c:=D x-A))
    (u.intervalIntegrable _ _) b
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at f
  rw [intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.abs.intervalIntegrable _ _)]
  change D x ≤ (∫ t in (0:ℝ)..l, D t) + A
  have j := intervalIntegral.integral_nonneg (μ:=volume) p n
  rcases le_total (D x-A) 0 with r|r
  · linarith only [r,j]
  nlinarith only [f,mul_le_mul_of_nonneg_right h r]

end

/-! ## Absorbing a space-dependent lower order coefficient -/

section
open intervalIntegral
variable {D G Y V P R : ℝ → ℝ} {l L c x y : ℝ}

/-- Downgrade a pointwise cost V times the energy to the integral of V.
The available slope term pays for the supremum on the entire curve. -/
theorem period_estimate (h : 1≤l) (e : P l=P 0)
    (u : Continuous D) (n : ∀ t∈Icc 0 l, 0≤D t)
    (d : ∀ t∈Icc 0 l, HasDerivAt D (G t) t) (v : Continuous G)
    (y : Continuous Y) (r : Continuous R) (w : Continuous V)
    (a : ∀ t∈Icc 0 l, 0≤V t) (b : (∫ t in (0:ℝ)..l, V t) ≤ L)
    (k : ∀ t∈Icc 0 l, ∃ p, HasDerivAt P p t ∧
      Y t + L*(D t+|G t|) ≤ p + c*D t + R t + V t*D t) :
    (∫ t in (0:ℝ)..l, Y t) ≤ c*(∫ t in (0:ℝ)..l, D t) + ∫ t in (0:ℝ)..l, R t := by
  have p : 0≤l := zero_le_one.trans h
  let U (t) := D t+|G t|
  have f : Continuous U := u.add v.abs
  let M := ∫ t in (0:ℝ)..l, U t
  have m : 0≤M := intervalIntegral.integral_nonneg p fun t i => add_nonneg (n t i) (abs_nonneg _)
  have o : Continuous (fun t => Y t + L*U t - (c*D t+R t+V t*M)) :=
    (y.add (f.const_mul L)).sub (((u.const_mul c).add r).add (w.mul_const M))
  have q := periodic_bound p e o (by
    intro t i
    obtain ⟨z,g,j⟩ := k t i
    refine ⟨z,g,sub_le_iff_le_add.mpr ?_⟩
    have l₁ : D t≤M := unit_control h i u n d v
    dsimp only [U] at *
    linarith only [j,mul_le_mul_of_nonneg_left l₁ (a t i)])
  erw [intervalIntegral.integral_sub ((y.add (f.const_mul L)).intervalIntegrable _ _)
      ((((u.const_mul c).add r).add (w.mul_const M)).intervalIntegrable _ _),
    intervalIntegral.integral_add (y.intervalIntegrable _ _) ((f.const_mul L).intervalIntegrable _ _),
    intervalIntegral.integral_add (((u.const_mul c).add r).intervalIntegrable _ _) ((w.mul_const M).intervalIntegrable _ _),
    intervalIntegral.integral_add ((u.const_mul c).intervalIntegrable _ _) (r.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at q
  change _ + L*M - (_ + _ * M) ≤ 0 at q
  linarith only [q,mul_le_mul_of_nonneg_right b m]

end

/-! ## Recovering a pointwise height from the first-order energy -/

section
open intervalIntegral
variable {D G Y V P R : ℝ → ℝ} {l L c x y : ℝ}
variable {W I Y₁ E : ℝ → ℝ}

/-- Only the height component needs a pointwise bound at the observation time. -/
theorem observed (h : 1≤l) (e : x∈Icc 0 l) (m : W x=1)
    (w : ∀ y, HasDerivAt W (I y) y) (d : ∀ y, HasDerivAt Y (Y₁ y) y)
    (ci : Continuous I) (cf : Continuous Y₁) (c : Continuous E)
    (b : ∀ y∈Icc 0 l, 0≤W y)
    (p : ∀ y∈Icc 0 l, |I y| ≤ 2*W y+E y) :
    (Y x)^2 ≤ 4*(∫ y in (0:ℝ)..l, W y*(Y y^2+Y₁ y^2)) +
      ∫ y in (0:ℝ)..l, E y*Y y^2 := by
  have u : Continuous W := continuous_iff_continuousAt.mpr fun y => (w y).continuousAt
  have v : Continuous Y := continuous_iff_continuousAt.mpr fun y => (d y).continuousAt
  let H (y) := W y * (Y y^2+Y₁ y^2)
  let K (y) := E y * Y y^2
  have ch : Continuous H := u.mul ((v.pow 2).add (cf.pow 2))
  have ck : Continuous K := c.mul (v.pow 2)
  let A (y) := W y*Y y^2
  let B (y) := I y*Y y^2+W y*(2*Y y*Y₁ y)
  have ca : Continuous A := u.mul (v.pow 2)
  have cb : Continuous B := (ci.mul (v.pow 2)).add (u.mul ((v.const_mul 2).mul cf))
  have s (y) (_ : y∈Icc 0 l) : HasDerivAt A (B y) y := by
    apply ((w y).mul ((d y).pow 2)).congr_deriv
    norm_num [B]
  have r := unit_control h e ca (fun y z => mul_nonneg (b y z) (sq_nonneg _)) s cb
  rw [show A x = Y x^2 from by simp [A,m]] at r
  apply r.trans
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add ((ch.const_mul 4).intervalIntegrable _ _)
    (ck.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (zero_le_one.trans h) ((ca.add cb.abs).intervalIntegrable _ _)
    (((ch.const_mul 4).add ck).intervalIntegrable _ _)
  intro y z
  unfold A B H K
  simp only [Pi.add_apply]
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Y y)),abs_of_nonneg (b y z)]
  have a : |2*Y y*Y₁ y| ≤ Y y^2 + Y₁ y^2 := by
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y y+Y₁ y)],by nlinarith [sq_nonneg (Y y-Y₁ y)]⟩
  have o := b y z
  linear_combination (Y y)^2*(p y z) + (W y)*a + 3*(W y)*sq_nonneg (Y₁ y)

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.local_primitive
#print axioms MigrationGeometry.Carrier.RelativeGraph.periodic_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.ordered_difference
#print axioms MigrationGeometry.Carrier.RelativeGraph.unit_control
#print axioms MigrationGeometry.Carrier.RelativeGraph.period_estimate
#print axioms MigrationGeometry.Carrier.RelativeGraph.observed
