import Migration.Carrier.TraceSpace.StrongInverse

/-! # A fixed-point theorem with adjustable relative weight of the two time norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Assembly Wiener
variable {a b H M K A B D R : ℝ} {N : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

structure Joint (N : ℤ) (j : ℕ) (R : ℝ) (f : Wiener.Field a b) (M : ℝ) : Prop where
  cap : Cap N j f (R*M)
  mass : Mass N j f M

namespace Joint
variable (h : Joint N j R f M)

theorem zero (N : ℤ) (j : ℕ) (R : ℝ) : Joint N j R (0 : Wiener.Field a b) 0 :=
  ⟨by rw [mul_zero]; exact Wiener.Bound.zero _ _ _,Wiener.Bound.zero _ _ _⟩

include h
theorem nn : 0 ≤ M := h.mass.nn
theorem enlarge (r : 0 ≤ R) (w : M ≤ A) : Joint N j R f A :=
  ⟨h.cap.enlarge (mul_le_mul_of_nonneg_left w r),h.mass.enlarge w⟩

theorem neg : Joint N j R (-f) M := ⟨h.cap.neg,h.mass.neg⟩

theorem add (u : Joint N j R g A) : Joint N j R (f+g) (M+A) :=
  ⟨by rw [mul_add]; exact h.cap.add u.cap,h.mass.add u.mass⟩

theorem sub (u : Joint N j R g A) : Joint N j R (f-g) (M+A) :=
  ⟨by rw [mul_add]; exact h.cap.sub u.cap,h.mass.sub u.mass⟩

theorem smul (z : ℂ) : Joint N j R (z • f) (‖z‖*M) :=
  ⟨by rw [mul_left_comm]; exact h.cap.smul z,h.mass.smul z⟩

theorem mul_left (u : Cap N j g A) : Joint N j R (g*f) (A*M) :=
  ⟨by rw [mul_left_comm]; exact u.mul h.cap,u.localize h.mass⟩

theorem mul_right (u : Cap N j g A) : Joint N j R (f*g) (M*A) := by
  rw [mul_comm f,mul_comm M]
  exact h.mul_left u

end Joint

end

/-! ## A closed graph of compatible pairs of coefficient sequences -/

section
open Evolution Frequency LongPeriod CellFourier Assembly Wiener
variable {a b H M K A B D R : ℝ} {N : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

abbrev Graph (a b : ℝ) := Space (Paths a b) × Space (Data a b)
namespace Graph
variable {x y : Graph a b}

def data (N : ℤ) (j : ℕ) (R : ℝ) (x : Graph a b) :=
  (R:ℂ) • Assembly.read (LongPeriod.weight N) j x.1

def integrated (N : ℤ) (j : ℕ) (x : Graph a b) :=
  Assembly.read (LongPeriod.weight N) j x.2

def Valid (N : ℤ) (j : ℕ) (R : ℝ) (x : Graph a b) :=
  integrated N j x = incl a b ∘ data N j R x

def field (N : ℤ) (j : ℕ) (R : ℝ) (x : Graph a b) := view N (data N j R x)

theorem spec (r : 0 < R) (N : ℤ) (j : ℕ) (x : Graph a b) :
    OrderSum (LongPeriod.weight N) j (data N j R x) ∧
      orderNorm (LongPeriod.weight N) j (data N j R x) = R * ‖x.1‖ := by
  obtain ⟨s,h⟩ := read_spec (long_weight N) j x.1
  obtain ⟨u,v⟩ := PhaseLinear.order_ratio (g:=data N j R x) s (fun i =>
    norm_smul (R:ℂ) (Assembly.read (LongPeriod.weight N) j x.1 i))
  rw [h,Complex.norm_of_nonneg r.le] at v
  exact ⟨u,v⟩

theorem closed (N : ℤ) (j : ℕ) (R : ℝ) : IsClosed {x : Graph a b | Valid N j R x} := by
  have t : Continuous (data (a:=a) (b:=b) N j R) :=
    ((Triple.read_cont N j).comp continuous_fst).const_smul (R:ℂ)
  have u : Continuous (integrated (a:=a) (b:=b) N j) :=
    (Triple.read_cont N j).comp continuous_snd
  refine isClosed_eq u (continuous_pi ?_)
  intro i
  exact (incl a b).continuous.comp ((continuous_apply i).comp t)

theorem valid_zero (N : ℤ) (j : ℕ) (R : ℝ) : Valid N j R (0 : Graph a b) := by
  funext i
  simp [integrated,data,Assembly.read]

theorem data_sub (N : ℤ) (j : ℕ) (R : ℝ) (x y : Graph a b) :
    data N j R (x-y) = data N j R x - data N j R y := by
  simp only [data,Prod.fst_sub,read_sub,smul_sub]

theorem Valid.sub (u : Valid N j R x) (v : Valid N j R y) : Valid N j R (x-y) := by
  unfold Valid at *
  rw [data_sub,show integrated N j (x-y) = integrated N j x - integrated N j y
    from read_sub _ _ _ _,u,v]
  ext1
  simp

theorem field_sub (r : 0 < R) (N : ℤ) (j : ℕ) (x y : Graph a b) :
    field N j R (x-y) = field N j R x - field N j R y := by
  rw [field,data_sub]
  exact view_sub (spec r N j x).1 (spec r N j y).1
end Graph

end

/-! ## The graph norm is exactly the simultaneous bound -/

section
open Evolution Frequency LongPeriod CellFourier Assembly Wiener
variable {a b H M K A B D R : ℝ} {N : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

namespace Graph
variable {x y : Graph a b}

theorem Valid.joint (v : Valid N j R x) (r : 0 < R) (h : ‖x‖ ≤ A) :
    Joint N j R (field N j R x) A := by
  rw [Prod.norm_def,max_le_iff] at h
  obtain ⟨u,w⟩ := spec r N j x
  refine ⟨⟨_,u,rfl,w.trans_le (mul_le_mul_of_nonneg_left h.1 r.le)⟩,_,u,rfl,?_⟩
  change orderNorm (LongPeriod.weight N) j (incl a b ∘ _) ≤ _
  rw [← v]
  exact (read_spec (long_weight N) j x.2).2.trans_le h.2

theorem Valid.bound (v : Valid N j R x) (r : 0 < R) (n : 0 < N)
    (h : Joint N j R (field N j R x) A) : ‖x‖ ≤ A := by
  rw [Prod.norm_def,max_le_iff]
  obtain ⟨u,w⟩ := spec r N j x
  have e : orderNorm (LongPeriod.weight N) j (data N j R x) ≤ R*A := h.cap.read n u
  rw [w] at e
  refine ⟨le_of_mul_le_mul_left e r,?_⟩
  rw [← (read_spec (long_weight N) j x.2).2]
  change orderNorm (LongPeriod.weight N) j (integrated N j x) ≤ _
  rw [v]
  exact h.mass.read n u

theorem onto (r : 0 < R) (n : 0 < N) (h : Joint N j R f M) :
    ∃ x : Graph a b, Valid N j R x ∧ field N j R x = f ∧ ‖x‖ ≤ M := by
  obtain ⟨p,s,e,_⟩ := h.cap
  have t := (PhaseLinear.order_ratio (g:=(R:ℂ)⁻¹ • p) s
    (fun i => norm_smul (R:ℂ)⁻¹ (p i))).1
  obtain ⟨u,k⟩ := pack_exists (long_weight N) t
  obtain ⟨w,m⟩ := pack_exists (long_weight N) (mass_sum s)
  let x : Graph a b := (u,w)
  have z : data N j R x = p := by
    unfold data x
    rw [k,smul_inv_smul₀ (by exact_mod_cast r.ne' : (R:ℂ) ≠ 0)]
  have d : Valid N j R x := by rw [Valid,z]; exact m
  have g : field N j R x = f := by rw [field,z,e]
  exact ⟨x,d,g,d.bound r n (g.symm ▸ h)⟩
end Graph

end

/-! ## Contraction in the two time norms with any positive relative weight -/

section
open Evolution Frequency LongPeriod CellFourier Assembly Wiener
variable {a b H M K A B D R : ℝ} {N : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable {F : Wiener.Field a b → Wiener.Field a b} (r : 0 < R)

def Compresses (N : ℤ) (j : ℕ) (R : ℝ) (F : Wiener.Field a b → Wiener.Field a b) (A : ℝ) :=
  ∀ {P Q d}, Joint N j R P A → Joint N j R Q A → Joint N j R (P-Q) d →
    Joint N j R (F P - F Q) (d/2)

include r
theorem joint_fixed_point (n : 0 < N) (u : 0 ≤ A)
    (m : ∀ {P}, Joint N j R P A → Joint N j R (F P) A) (s : Compresses N j R F A) :
    ∃ P, Joint N j R P A ∧ F P = P := by
  let K := {x : Graph a b | Graph.Valid N j R x} ∩ Metric.closedBall 0 A
  have c : IsClosed K := (Graph.closed _ _ _).inter Metric.isClosed_closedBall
  have : CompleteSpace K := c.isComplete.completeSpace_coe
  have z : (0 : Graph a b) ∈ K :=
    ⟨Graph.valid_zero _ _ _,Metric.mem_closedBall.mpr (by simpa using u)⟩
  have : Nonempty K := ⟨⟨0,z⟩⟩
  let V (x : K) := Graph.field N j R x.val
  have h (x : K) : Joint N j R (V x) A :=
    Graph.Valid.joint x.property.1 r (by simpa using Metric.mem_closedBall.mp x.property.2)
  have g (x : K) : ∃ y : K, V y = F (V x) := by
    obtain ⟨y,l,b,t⟩ := Graph.onto r n (m (h x))
    exact ⟨⟨y,l,Metric.mem_closedBall.mpr (by simpa using t)⟩,b⟩
  choose G v using g
  have w (x y : K) : dist (G x) (G y) ≤ dist x y / 2 := by
    have b := (Graph.Valid.sub x.property.1 y.property.1).joint r
      (le_refl ‖x.val - y.val‖)
    rw [Graph.field_sub r] at b
    have v₁ : Joint N j R (V (G x) - V (G y)) (‖x.val - y.val‖ / 2) := by
      rw [v,v]
      exact s (h x) (h y) b
    change dist (G x).val (G y).val ≤ dist x.val y.val / 2
    rw [dist_eq_norm,dist_eq_norm]
    apply (Graph.Valid.sub (G x).property.1 (G y).property.1).bound r n
    rw [Graph.field_sub r]
    exact v₁
  have k : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    push_cast
    linarith [w x y]
  let x := ContractingWith.fixedPoint G k
  have e : G x = x := k.fixedPoint_isFixedPt
  exact ⟨V x,h x,(v x).symm.trans (congrArg V e)⟩

theorem Compresses.solve (n : 0 < N) (s : Compresses N j R F A) (u : Joint N j R (F 0) (A/2)) :
    ∃ P, Joint N j R P A ∧ F P = P := by
  have k : 0 ≤ A := by linarith [u.nn]
  refine joint_fixed_point r n k ?_ s
  intro P h
  have z := (Joint.zero (a:=a) (b:=b) N j R).enlarge r.le k
  have e := (s h z (d:=A) (by simpa only [sub_zero])).add u
  rwa [sub_add_cancel,add_halves] at e

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Joint.add
#print axioms MigrationGeometry.Carrier.TraceSpace.Joint.mul_left
#print axioms MigrationGeometry.Carrier.TraceSpace.Graph.closed
#print axioms MigrationGeometry.Carrier.TraceSpace.Graph.field_sub
#print axioms MigrationGeometry.Carrier.TraceSpace.Graph.onto
#print axioms MigrationGeometry.Carrier.TraceSpace.joint_fixed_point
#print axioms MigrationGeometry.Carrier.TraceSpace.Compresses.solve
