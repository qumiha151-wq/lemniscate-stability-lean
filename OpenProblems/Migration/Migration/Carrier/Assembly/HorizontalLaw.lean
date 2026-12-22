import Migration.Carrier.Assembly.SimultaneousRepair

/-! # Linearity and agreement of the horizontal law in physical variables -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Assembly

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

theorem null_coeff (H : Tangent) (A B : ℝ) (i p : Slot) :
    MovingFrame.block A B 0 H.system.C i p = 0 := by
  ext t
  change (diffSymbol p.2 ^ 0) • cf 0 ((Tangent.null.mat i.1 p.1).atTime t.val) (i.2-p.2) = (0:ℂ)
  have e : (Tangent.null.mat i.1 p.1).atTime t.val = fun _ => 0 := by
    funext x
    simp [Plane.mat,Tangent.null,Factor.atTime,Evolution.slice,component]
  rw [e]
  simp [cf,avg]

def topJet (N : ℤ) (y : Slot → E) := (Modulation.clockFactor:ℂ) • jets N 2 y

def lowJet (N : ℤ) (y : Slot → E) :=
  (Modulation.clockFactor:ℂ) • ((N:ℂ)⁻¹ • jets N 1 y)

omit [CompleteSpace E] in
theorem physical_row (H : Tangent) (y : Slot → Paths a b) (i p : Slot) :
    spatialRow g T H ((TwoModes.rate N:ℂ) • (S.out ∘ y)) i p =
      productRow g T H.system.A (topJet N (S.out ∘ y)) i p +
      productRow g T H.system.B (lowJet N (S.out ∘ y)) i p := by
  rw [spatialRow,MovingFrame.System.coeff,null_coeff,add_zero]
  simp only [productRow,
    MovingFrame.block,pow_zero,one_smul,map_add,map_smul,topJet,lowJet,Pi.smul_apply,
    jets,Function.comp_apply,split_symbol,TwoModes.rate,PhaseLinear.speed,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_intCast,T.out]
  simp only [← map_smul,← map_add]
  congr 1
  simp only [map_add,map_smul]
  ext t
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

end

/-! ## Absolute convergence of every row in the horizontal law -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

omit [CompleteSpace E] in
theorem order_scalar {I : Type*} {w : I → ℝ} {x : I → E} (u : ℂ) (t : OrderSum w j x) :
    OrderSum w j (u • x) :=
  (order_ratio (g:=u • x) (c:=‖u‖) t (fun i => norm_smul u (x i))).1

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem add_mem {I : Type*} {w : I → ℝ} {x v : I → E}
    (h : ∀ i, 0 ≤ w i) (t : OrderSum w j x) (l : OrderSum w j v) : OrderSum w j (x+v) := by
  have e : OrderSum w j (-v) := by simpa only [OrderSum,Pi.neg_apply,norm_neg] using l
  simpa only [sub_neg_eq_add] using (order_sub h t e).1

def slowOut (N : ℤ) (S : Scale a b E) (y : Slot → Paths a b) :=
  (TwoModes.rate N:ℂ) • (S.out ∘ y)

def corrected (H : Tangent) (y : Slot → Paths a b) (z : Slot → E) :=
  z - spatial g T H (slowOut N S y)

theorem spatial_rows (n : 0 < N) (H : Tangent) (t : Planar N S j η y z C) :
    (∀ i, HasSum (spatialRow g T H (slowOut N S y) i) (spatial g T H (slowOut N S y) i)) ∧
    (spatial g T H (slowOut N S y) =
      mult g T H.system.A (topJet N (S.out ∘ y)) + mult g T H.system.B (lowJet N (S.out ∘ y))) ∧
    OrderSum (bandSize N) j (corrected T g H y z) := by
  obtain ⟨r,u⟩ := product_sum g T n H.system.A
    (order_scalar (Modulation.clockFactor:ℂ) (t.space 0 (by decide)).1)
  obtain ⟨l,v⟩ := product_sum g T n H.system.B
    (order_scalar (Modulation.clockFactor:ℂ) t.slope.1)
  have e (i) : HasSum (spatialRow g T H (slowOut N S y) i)
      ((mult g T H.system.A (topJet N (S.out ∘ y)) + mult g T H.system.B (lowJet N (S.out ∘ y))) i) :=
    ((r i).add (l i)).congr_fun (fun p => physical_row T g H y i p)
  have m : spatial g T H (slowOut N S y) =
      mult g T H.system.A (topJet N (S.out ∘ y)) + mult g T H.system.B (lowJet N (S.out ∘ y)) :=
    funext fun i => (e i).tsum_eq
  have h (i) := (band_pos N i).le
  refine ⟨fun i => (e i).summable.hasSum,m,?_⟩
  rw [corrected,m]
  have z₀ := (t.time 0 (by decide)).1
  rw [jets_zero] at z₀
  exact (order_sub h z₀ (add_mem h u v)).1

end

/-! ## Linearity of the actual horizontal scalar law on the displacement domain -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

theorem mult_linear (n : 0 < N) (P : MovingFrame.Mat)
    (t : OrderSum (bandSize N) j x) (r : OrderSum (bandSize N) j x') (u : ℂ) :
    mult g T P (u • x + x') = u • mult g T P x + mult g T P x' := by
  funext i
  apply HasSum.tsum_eq
  apply ((((product_sum g T n P t).1 i).const_smul u).add
    ((product_sum g T n P r).1 i)).congr_fun
  intro p
  simp only [productRow,Pi.add_apply,Pi.smul_apply,map_add,map_smul]

theorem normal_linear (t : OrderSum (bandSize N) j x) (r : OrderSum (bandSize N) j x')
    (u : ℂ) :
    normalOut N (u • x + x') = u • normalOut N x + normalOut N x' := by
  funext i
  apply HasSum.tsum_eq
  apply (((folded_sum (normal_bound t).1 i).const_smul u).add
    (folded_sum (normal_bound r).1 i)).congr_fun
  intro p
  simp only [normalLift,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ u]
  exact add_add_add_comm ..

omit [CompleteSpace E] in
theorem slow_linear (N : ℤ) (S : Scale a b E) (y y' : Slot → Paths a b) (u : ℂ) :
    slowOut N S (u • y + y') = u • slowOut N S y + slowOut N S y' := by
  funext i
  simp only [slowOut,Pi.add_apply,Pi.smul_apply,Function.comp_apply,map_add,map_smul,smul_add,
    smul_comm _ u]

theorem horizontal_linear (n : 0 < N) (H : Tangent)
    (t : Planar N S j η y z C) (r : Planar N S j η y' z' K) (u : ℂ) :
    horizontal g T H (u • y + y') (u • z + z') =
      u • horizontal g T H y z + horizontal g T H y' z' := by
  obtain ⟨a,_,v⟩ := spatial_rows T g n H t
  obtain ⟨b,_,w⟩ := spatial_rows T g n H r
  have h : spatial g T H (slowOut N S (u • y + y')) =
      u • spatial g T H (slowOut N S y) + spatial g T H (slowOut N S y') := by
    funext i
    apply HasSum.tsum_eq
    apply (((a i).const_smul u).add (b i)).congr_fun
    intro p
    simp only [spatialRow,slow_linear,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  have e : corrected T g H (u • y + y') (u • z + z') =
      u • corrected T g H y z + corrected T g H y' z' := by
    unfold corrected
    rw [h,add_sub_add_comm,smul_sub]
  change normalOut N (mult g T H.divide.mat (corrected T g H _ _)) = _
  rw [e,mult_linear T g n _ v w,
    normal_linear (product_sum g T n _ v).2 (product_sum g T n _ w).2]
  rfl

end

/-! ## The horizontal principal part commutes with the inclusion of continuous paths -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

variable {Y₀ : Slot → Paths a b} {U V : ℤ → Paths a b}

omit [CompleteSpace E] in
theorem mult_map (n : 0 < N) (P : MovingFrame.Mat)
    (t : OrderSum (bandSize N) j y) :
    S.out ∘ mult g (supTimes a b) P y = mult g T P (S.out ∘ y) := by
  funext i
  symm
  apply HasSum.tsum_eq
  apply (S.out.hasSum ((product_sum g (supTimes a b) n P t).1 i)).congr_fun
  intro p
  exact T.out _ _

omit [CompleteSpace E] in
theorem normal_map (S : Scale a b E) (t : OrderSum (bandSize N) j y) :
    S.out ∘ normalOut N y = normalOut N (S.out ∘ y) := by
  funext i
  symm
  apply HasSum.tsum_eq
  apply (S.out.hasSum (folded_sum (normal_bound t).1 i)).congr_fun
  intro p
  simp only [Function.comp_apply,normalLift,map_add,map_smul]

omit [CompleteSpace E] in
theorem slow_map (N : ℤ) (S : Scale a b E) (y : Slot → Paths a b) :
    S.out ∘ slowOut N (supScale a b) y = slowOut N S y := by
  funext i
  rw [Function.comp_apply,slowOut,slowOut,Pi.smul_apply,Pi.smul_apply,map_smul]
  rfl

omit [CompleteSpace E] in
theorem horizontal_map (n : 0 < N) (H : Tangent) (t : Planar N (supScale a b) j η y y' C) :
    S.out ∘ horizontal g (supTimes a b) H y y' = horizontal g T H y (S.out ∘ y') := by
  obtain ⟨r,_,w⟩ := spatial_rows (supTimes a b) g n H t
  have e : S.out ∘ spatial g (supTimes a b) H (slowOut N (supScale a b) y) =
      spatial g T H (slowOut N S y) := by
    funext i
    symm
    apply HasSum.tsum_eq
    apply (S.out.hasSum (r i)).congr_fun
    intro p
    rw [← slow_map]
    exact T.out _ _
  have h : S.out ∘ corrected (supTimes a b) g H y y' =
      corrected T g H y (S.out ∘ y') := by
    unfold corrected
    rw [← e]
    funext i
    simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  have l := (product_sum g (supTimes a b) n H.divide.mat w).2
  exact (normal_map S l).trans (congrArg (normalOut N) ((mult_map T g n _ w).trans
    (congrArg (mult g T H.divide.mat) h)))

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.physical_row
#print axioms MigrationGeometry.Carrier.Assembly.spatial_rows
#print axioms MigrationGeometry.Carrier.Assembly.horizontal_linear
#print axioms MigrationGeometry.Carrier.Assembly.horizontal_map
