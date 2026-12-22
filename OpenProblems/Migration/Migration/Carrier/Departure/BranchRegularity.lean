import Migration.Carrier.Departure.StripSeries
import Migration.Carrier.Departure.SubcriticalExit

/-! # Space and time derivatives from the convergent branch on a two-sided strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

/-- A fixed convergent expansion, independent of where the past orbit is cut. -/
structure Branch where
  D : Frequency.JacobiBasis 0
  j : ℕ
  V : Jet
  δ : ℝ
  X : Space
  negative : V.Negative Jet.ground
  unit : mass V.v = 1
  side : V.jump < 0
  pos : 0 < δ
  law : Exact D j V δ X

open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

theorem exists_branch (j : ℕ) : ∃ A : Branch, A.j = j := by
  obtain ⟨D,V,δ,X,p,m,n,k,e,_⟩ := ancient_ready j
  exact ⟨⟨D,j,V,δ,X,p,m,n,k,e⟩,rfl⟩

def surface (a : ℝ) := profile A.D A.j A.V A.δ A.X (a^2)
def velocity (z : Parameters) := profileSpeed A.D A.j A.V A.δ A.X (z.1^2) z.2
def data (z : Parameters) := entries (A.surface z.1) z.2 (A.velocity z)
def channel (i : Fin 6) (z : Parameters) := select (A.data z) i

theorem seed_cont : Continuous (fun x => select (seed A.V x) i) := by
  fin_cases i
  · exact A.V.cv
  · exact A.V.cu
  · exact A.V.cw
  · exact A.V.cz
  · exact A.V.cr
  exact continuous_const.mul A.V.cv

theorem seed_bounded : ∃ M, ∀ x, ‖select (seed A.V x) i‖ ≤ M := by
  obtain ⟨M,_,e⟩ := seed_bound A.negative A.j
  refine ⟨M,fun x => ?_⟩
  simpa only [Complex.norm_real] using (e i).point (⟨1,zero_lt_one,le_rfl⟩,x)

def coeff : Strip.Coeff where
  row
    | 0 => fun x => A.δ*select (seed A.V x) i
    | n+1 => fun x => select (powerJet A.D A.j A.X n x) i
  cont := by
    rintro (_|n)
    · exact continuous_const.mul (A.seed_cont i)
    exact power_cont A.D A.j A.X i n
  bound
    | 0 => ‖A.δ‖*(A.seed_bounded i).choose
    | n+1 => cost A.j * ‖A.X n‖
  sum := (summable_nat_add_iff 1).mp
    ((Space.norm_sum A.X).summable.mul_left (cost A.j))
  size := by
    rintro (_|n) x
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((A.seed_bounded i).choose_spec x) (norm_nonneg _)
    exact power_size A.D A.j A.X i x n

end Branch

end

/-! ## Each of the six physical components is a smooth amplitude series -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

theorem split_channel (p : z ∈ Strip.domain) :
    A.channel i z = z.1^2*A.δ*select (seed A.V z.2) i +
      higher A.D A.j A.X i (z.1^2) z.2 := by
  have h : |z.1^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Strip.square_bound p.1).le
  simp only [channel,data,surface,velocity,profile,dif_pos h,Jet.mix,jetAt,profileSpeed,
    one_mul]
  fin_cases i <;> rfl

theorem channel_resolution :
    EqOn (A.channel i) ((A.coeff i).value 0) Strip.domain := by
  intro z p
  rw [A.split_channel i z p,Strip.Coeff.value,
    ((A.coeff i).summable 0 z.1 z.2 p.1).tsum_eq_zero_add]
  congr 1
  · change _ = Strip.term 0 (2*(0+1)) z.1 * (A.δ*select (seed A.V z.2) i)
    simp [Strip.term,mul_assoc]
  apply tsum_congr
  intro n
  change (z.1^2)^(n+2) * _ = Strip.term 0 (2*(n+1+1)) z.1 *
    select (powerJet A.D A.j A.X n z.2) i
  rw [← pow_mul]
  simp [Strip.term]

theorem channel_start : Strip.Layers 0 Strip.domain (A.channel i) :=
  (A.coeff i).recover _ (A.channel_resolution i)

theorem channel_zero (x : ℝ) : A.channel i (0,x) = 0 := by
  rw [A.split_channel i (0,x) (by
    exact ⟨show (0:ℝ) ∈ Strip.band by norm_num [Strip.band],mem_univ _⟩)]
  simp [higher,zero_pow]

end Branch

end

/-! ## A spatial derivative gain with the full amplitude dependence -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

def Link (i k : Fin 6) := ∀ (V : Jet) (w x : ℝ),
  HasDerivAt (fun y => select (entries V y (w*V.v y)) i)
    (select (entries V x (w*V.v x)) k) x

theorem next_coeff (k : Fin 6) (a : Link i k) :
    ∀ n x, HasDerivAt ((A.coeff i).row n) ((A.coeff k).row n x) x := by
  rintro (_|n) x
  · exact (a A.V growth x).const_mul A.δ
  exact a (response (Space.row_sum A.j A.X n) A.D n) (rate n) x

def Order (A : Branch) (m : ℕ) (i : Fin 6) := Strip.Layers m Strip.domain (A.channel i)

theorem advance (k : Fin 6) (a : Link i k) {m : ℕ} (h : A.Order m i) (d : A.Order m k) :
    A.Order (m+1) i :=
  Strip.Layers.gain h d Strip.opened
    ((A.coeff i).derivatives (A.coeff k) (A.channel_resolution i) (A.channel_resolution k)
      (A.next_coeff i k a))

theorem lower_channels {m : ℕ} (h : ∀ i, A.Order m i) :
    A.Order (m+1) 0 ∧ A.Order (m+1) 1 ∧ A.Order (m+1) 2 ∧ A.Order (m+1) 3 :=
  ⟨A.advance 0 1 (fun V _ => V.dv) (h 0) (h 1),
   A.advance 1 2 (fun V _ => V.du) (h 1) (h 2),
   A.advance 2 3 (fun V _ => V.dw) (h 2) (h 3),
   A.advance 3 4 (fun V _ => V.dz) (h 3) (h 4)⟩

end Branch

end

/-! ## Time velocity as a smooth multiple of an amplitude derivative -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

def run (a t : ℝ) := a * exp (growth/2*t)

theorem run_d (a t : ℝ) : HasDerivAt (run a) (growth/2 * run a t) t := by
  apply ((((hasDerivAt_id' t).const_mul (growth/2)).exp).const_mul a).congr_deriv
  unfold run
  ring

theorem square_run_d (a t : ℝ) :
    HasDerivAt (fun s => run a s ^ 2) (growth * run a t ^ 2) t := by
  apply ((run_d a t).fun_pow 2).congr_deriv
  norm_num
  ring

theorem time_identity (p : z ∈ Strip.domain) :
    A.channel 5 z = Strip.ampD (A.channel 0) z * (growth/2*z.1) := by
  have h : run z.1 0 = z.1 := by simp [run]
  have a : |run z.1 0 ^ 2| < 1 := by
    rw [h,abs_of_nonneg (sq_nonneg _)]
    exact Strip.square_bound p.1
  have w := profile_time A.D A.j A.X z.2 A.V A.δ (square_run_d z.1) a
  rw [h] at w
  have u := (A.channel_start 0).next 0 z p
  have d := u.comp_of_eq 0 (run_d z.1 0) h.symm
  rw [h] at d
  exact w.unique d

theorem time_gain {m : ℕ} (h : A.Order m 0) : A.Order m 5 := by
  have c : Strip.Layers m Strip.domain (fun z => growth/2*z.1) :=
    Strip.of_smooth _ Strip.opened (fun _ _ => contDiffAt_const.mul contDiffAt_fst)
  have u := ((Strip.Layers.shift h).pair c Strip.opened).map Strip.opened
    (fun p : ℝ × ℝ => p.1*p.2) (fun _ _ => contDiffAt_fst.mul contDiffAt_snd)
  exact u.congr Strip.opened (fun z p => A.time_identity z p)

end Branch

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Branch.exists_branch
#print axioms MigrationGeometry.Carrier.Departure.Branch.channel_start
#print axioms MigrationGeometry.Carrier.Departure.Branch.channel_zero
#print axioms MigrationGeometry.Carrier.Departure.Branch.lower_channels
#print axioms MigrationGeometry.Carrier.Departure.Branch.time_identity
#print axioms MigrationGeometry.Carrier.Departure.Branch.time_gain
