import PhaseHullFlow.StrictHulls

/-! # A disk of one sixth the minimum width -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def twice (x y z : ℂ) := (y.re-x.re)*(z.im-x.im)-(y.im-x.im)*(z.re-x.re)
def bary (x y z : ℂ) := (1/3:ℝ) • (x+y+z)
theorem perp {A B : ℝ} (j : A^2+B^2=1) : (-B)^2+A^2=1 := by linarith only [j]

theorem value_axis (j : A^2+B^2=1) (x : ℂ) : (axis j).L x=A*x.re+B*x.im := rfl

theorem cyclic (j : A^2+B^2=1) (x y z : ℂ) (d : ℝ) :
    twice x y z =
      (d-(axis j).L x)*(axis (perp j)).L (z-y)+
      (d-(axis j).L y)*(axis (perp j)).L (x-z)+
      (d-(axis j).L z)*(axis (perp j)).L (y-x) := by
  simp only [value_axis,Complex.sub_re,Complex.sub_im]
  calc
    _ = (A^2+B^2)*twice x y z := by rw [j,one_mul]
    _ = _ := by unfold twice;ring

theorem inradius (j : A^2+B^2=1)
    (b : 0<D₀) (e : w/2*D₀≤|twice z₀ z₁ z₂|)
    (u : ‖z₂-z₁‖≤D₀) (v : ‖z₀-z₂‖≤D₀) (l : ‖z₁-z₀‖≤D₀)
    (h₀ : (axis j).L z₀≤d) (h₁ : (axis j).L z₁≤d) (h₂ : (axis j).L z₂≤d) :
    (axis j).L (bary z₀ z₁ z₂)+w/6≤d := by
  have z {x y : ℂ} (h : (axis j).L x≤d) (m : ‖y‖≤D₀) :
      |(d-(axis j).L x)*(axis (perp j)).L y|≤(d-(axis j).L x)*D₀ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_left (((axis (perp j)).bd y).trans m) (sub_nonneg.mpr h)
  rw [cyclic j _ _ _ d] at e
  have k := e.trans ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (z h₀ u) (z h₁ v))) (z h₂ l)))
  rw [bary,map_smul,map_add,map_add,smul_eq_mul]
  apply le_of_mul_le_mul_right _ b
  linarith only [k]
end Disk

end

/-! ## A diameter and a third point chosen by perpendicular width -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def wide (R : Set ℂ) (w : ℝ) :=
  ∀ A B,∀ j : A^2+B^2=1,∃ x∈R,∃ y∈R,w≤(axis j).L x-(axis j).L y

theorem triangle (l : IsCompact R₁) (i : 0<w) (h : wide R₁ w) :
    ∃ x∈R₁,∃ y∈R₁,∃ z∈R₁,∃ D>0,w/2*D≤|twice x y z| ∧
      ‖z-y‖≤D ∧ ‖x-z‖≤D ∧ ‖y-x‖≤D := by
  obtain ⟨p,u,q,v,e⟩ := h 1 0 (by norm_num)
  let f : ℂ × ℂ → ℝ := fun r => ‖r.2-r.1‖
  obtain ⟨⟨x,y⟩,⟨a,b⟩,r⟩ := (l.prod l).exists_isMaxOn
    ⟨(q,p),v,u⟩ (show ContinuousOn f _ from (continuous_snd.sub continuous_fst).norm.continuousOn)
  let d := ‖y-x‖
  have m {p q : ℂ} (u : p∈R₁) (v : q∈R₁) : ‖p-q‖≤d := r (a:=(q,p)) ⟨v,u⟩
  have o : 0<d := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr (show p≠q by
    rintro rfl;linarith only [i,e]))) (m u v)
  have j : (-(y.im-x.im)/d)^2+((y.re-x.re)/d)^2=1 := by
    have z : d^2=(y.im-x.im)^2+(y.re-x.re)^2 := by
      rw [show d=‖y-x‖ from rfl,Complex.sq_norm,Complex.normSq_apply,
        Complex.sub_im,Complex.sub_re]
      ring
    rw [div_pow,div_pow,neg_sq,←add_div,←z,div_self (pow_ne_zero _ o.ne')]
  obtain ⟨g,s,k,t,v⟩ := h _ _ j
  have z (p : ℂ) : twice x y p=((axis j).L p-(axis j).L x)*d := by
    rw [value_axis,value_axis]
    unfold twice
    field_simp
    ring
  refine ⟨x,a,y,b,?_⟩
  by_cases e₀ : w/2≤(axis j).L g-(axis j).L x
  · refine ⟨g,s,d,o,?_,m s b,m a s,m b a⟩
    rw [z];exact (mul_le_mul_of_nonneg_right e₀ o.le).trans (le_abs_self _)
  refine ⟨k,t,d,o,?_,m t b,m a t,m b a⟩
  rw [z,abs_mul,abs_of_pos o]
  exact mul_le_mul_of_nonneg_right (by linarith only [e₀,v,neg_le_abs ((axis j).L k-(axis j).L x)]) o.le
end Disk

end

/-! ## A common center from a lower bound for all projected widths -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def width (X Y : ℝ → ℝ → ℝ) (a A B : ℝ) :=
  supportAt X Y A B a + supportAt X Y (-A) (-B) a

def plot (X Y : ℝ → ℝ → ℝ) (a x : ℝ) : ℂ :=
  Complex.ofReal (lift X a x) + Complex.ofReal (lift Y a x)*Complex.I

variable (prof : Profile u₁ P τ m₁ X Y)
include prof

theorem supporting_point (a : ℝ) (dir : A^2+B^2=1) :
    ∃ z∈plot X Y a '' Icc (0:ℝ) 1,(axis dir).L z=supportAt X Y A B a ∧
    ∀ y∈plot X Y a '' Icc (0:ℝ) 1,(axis dir).L y≤supportAt X Y A B a := by
  have i : Continuous (screen X Y A B a) :=
    (screen_ct prof).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,j,k,h⟩ := peak_max zero_lt_one i.continuousOn
  have g (u) : (axis dir).L (plot X Y a u)=screen X Y A B a u := by
    rw [value_axis]
    simp [plot,screen,projected,along,dot]
  refine ⟨_,mem_image_of_mem _ j,(g x).trans k,?_⟩
  rintro _ ⟨y,l,rfl⟩
  exact (g y).trans_le (h y l)

theorem from_width (p : 0<w) (h : ∀ A B,A^2+B^2=1 → w≤width X Y a A B) :
    supports X Y a (w/6) := by
  let R := plot X Y a '' Icc (0:ℝ) 1
  have i : IsCompact R := by
    have l : Continuous (fun x => lift X a x) :=
      (joint prof.one).comp (continuous_const.prodMk continuous_id)
    have g : Continuous (fun x => lift Y a x) :=
      (joint prof.two).comp (continuous_const.prodMk continuous_id)
    exact isCompact_Icc.image ((Complex.continuous_ofReal.comp l).add
      ((Complex.continuous_ofReal.comp g).mul continuous_const))
  have j : wide R w := by
    intro A B y
    obtain ⟨x,k,e,_⟩ := supporting_point prof a y
    have z : (-A)^2+(-B)^2=1 := by simpa using y
    obtain ⟨u,b,m,_⟩ := supporting_point prof a z
    refine ⟨x,k,u,b,?_⟩
    have l := h A B y
    rw [width,←e,←m,value_axis,value_axis] at l
    rw [value_axis,value_axis]
    linarith only [l]
  obtain ⟨x,u,y,v,z,b,D,d,q,k,r,l⟩ := triangle i p j
  refine ⟨bary x y z,?_⟩
  intro A B dir
  obtain ⟨_,_,_,g⟩ := supporting_point prof a dir
  exact inradius dir d q k r l (g _ u) (g _ v) (g _ b)
end Disk

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Disk.cyclic
#print axioms MigrationGeometry.PhaseHulls.Disk.inradius
#print axioms MigrationGeometry.PhaseHulls.Disk.triangle
#print axioms MigrationGeometry.PhaseHulls.Disk.supporting_point
#print axioms MigrationGeometry.PhaseHulls.Disk.from_width
