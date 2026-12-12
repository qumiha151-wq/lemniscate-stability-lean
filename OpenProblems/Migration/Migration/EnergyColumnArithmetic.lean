import Migration.EnergyColumnPack
import Migration.EnergyRowsTotal

/-! Time convolution of packed spatial coefficients. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
set_option maxHeartbeats 1200000

def times (a b : Code) : Code :=
  let p := a.1*b.1
  let q := a.2*b.2
  (p-q,(a.1+a.2)*(b.1+b.2)-p-q)
def minus (a b : Code) : Code := (a.1-b.1,a.2-b.2)
def mul (m : ℤ) (a : Code) : Code := (m*a.1,m*a.2)
def realSquare (a : Code) : ℤ := (a.1-a.2)*(a.1+a.2)

theorem complex_times (a b : Code) : complex (times a b)=complex a * complex b := by
  simp [complex,times,gauss]
  linear_combination -(a.2:ℂ)*b.2*Complex.I_sq

theorem complex_minus (a b : Code) : complex (minus a b)=complex a - complex b := by
  simp [complex,minus,gauss]
  ring

theorem complex_mul (m : ℤ) (a : Code) : complex (mul m a)=m * complex a := by
  simp [complex,mul,gauss]
  ring

theorem real_square (a : Code) : (realSquare a:ℝ)=(complex a ^ 2).re := by
  simp [realSquare,complex,gauss,sq]
  ring

def fold (f : ℤ → Code) : List ℤ → Code
  | [] => (0,0)
  | i::l => plus (f i) (fold f l)

def order : List ℤ := [-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10]

def product (p q : ℤ → Code) (j : ℤ) :=
  fold (fun k => times (p k) (q (j-k))) order

theorem fold_sum (f : ℤ → Code) (l : List ℤ) (h : l.Nodup) :
    complex (fold f l)=∑ i∈l.toFinset, complex (f i) := by
  induction l with
  | nil => simp [fold,complex,KernelMoments.gauss]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [fold,complex_plus,ih b,List.toFinset_cons,Finset.sum_insert (by simpa using a)]

theorem product_sum (p q : ℤ→Code) (j : ℤ) :
    complex (product p q j) =
      ∑ k∈Finset.Icc (-10:ℤ) 10, complex (p k) * complex (q (j-k)) := by
  rw [product,fold_sum _ _ (by decide +kernel)]
  have e : order.toFinset=Finset.Icc (-10:ℤ) 10 := by
    ext i
    simp [order]
    omega
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => complex_times _ _

def Gather (p : Series) (u : ℤ → Code) : Prop :=
  ∀j, pack p j 5400 320 = complex (u j)

theorem Gather.product_eq {p q : Series} {u v : ℤ → Code}
    (a : Gather p u) (b : Gather q v)
    (bp : Box 10 5400 p) (bq : Box 10 5400 q) (j : ℤ) :
    pack (convolve p q) j 10800 320 = complex (product u v j) := by
  have hp : Box 10 (↑(5400:ℕ)) p := by norm_num; exact bp
  have hq : Box 10 (↑(5400:ℕ)) q := by norm_num; exact bq
  rw [show (10800:ℕ) = 5400+5400 from rfl,pack_product hp hq,product_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [a k,b (j-k)]

theorem row_check {p : Series} {u : Code} {j b : ℤ}
    (a : pack p j 10800 320 = complex u) (e : read 320 21600 (realSquare u)=b) :
    RowCheck p j b :=
  ⟨realSquare u,by rw [a,real_square],e⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.Gather.product_eq
