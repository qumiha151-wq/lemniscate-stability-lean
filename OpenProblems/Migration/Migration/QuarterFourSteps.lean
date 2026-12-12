import Migration.QuarterValidatedStep
import Migration.RestartPrefixPicard

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter

def endTime {h : ℝ} (hh : 0<h) : Icc (0:ℝ) h := ⟨h,hh.le,le_rfl⟩
def startTime {h : ℝ} (hh : 0<h) : Icc (0:ℝ) h := ⟨0,le_rfl,hh.le⟩

def radius : ℝ := 1/10^7
def defectBudget : ℝ := 137/10^14
def lipBudget : ℝ := 56/100
def budget : ℕ → ℝ
  | 0 => 201/10^12
  | j+1 => (budget j+defectBudget)/(1-lipBudget)

theorem budget_room (j : ℕ) (hj : j<4) :
    lipBudget*radius+(budget j+defectBudget)≤radius := by
  interval_cases j <;> norm_num [lipBudget,radius,defectBudget,budget]

theorem budget_tight (j : ℕ) (hj : j≤4) : budget j<6/10^9 := by
  interval_cases j <;> norm_num [lipBudget,defectBudget,budget]

private def selectPath {h : ℝ} (hh : 0<h) (d : Data) (a : Spectrum h) (K : ℝ) (hk : 1≤K) : Spectrum h := by
  classical
  exact if ex : ∃ x : Spectrum h, picard hh d x=x ∧ ‖encode hk (x-a)‖≤radius then Classical.choose ex else 0

private theorem selected {h K : ℝ} (hh : 0<h) (hk : 1≤K) (d : Data) (a : Spectrum h)
    (j : ℕ) (hj : j<4) (start : ‖encode hk (d-slice a (startTime hh))‖≤budget j)
    (cond : StepBounds hh hk a radius defectBudget lipBudget) :
    let x := selectPath hh d a K hk
    picard hh d x=x ∧ ‖encode hk (x-a)‖≤budget (j+1) := by
  obtain ⟨v,fv,tight,vr,un⟩ := validated_step hh hk d a (by norm_num [radius])
    (by norm_num [lipBudget]) (by norm_num [lipBudget]) start cond (budget_room j hj)
  have ex : ∃ x : Spectrum h, picard hh d x=x ∧ ‖encode hk (x-a)‖≤radius := ⟨v,fv,vr⟩
  have close := un _ (Classical.choose_spec ex).1 (Classical.choose_spec ex).2
  simp only [selectPath,dif_pos ex,close]
  exact ⟨fv,tight⟩

structure FourBounds {h K : ℝ} (hh : 0<h) (hk : 1≤K) (a : ℕ → Spectrum h) (d : Data) : Prop where
  start : ‖encode hk (d-slice (a 0) (startTime hh))‖≤budget 0
  step : ∀ i, i<4 → StepBounds hh hk (a i) radius defectBudget lipBudget
  seam : ∀ i, i<3 → slice (a i) (endTime hh)=slice (a (i+1)) (startTime hh)

/-- The incoming data always use the outgoing trace of the actual fixed
point. The archived data are used only in error estimates. -/
def incoming {h K : ℝ} (hh : 0<h) (hk : 1≤K) (d : Data) (a : ℕ → Spectrum h) : ℕ → Data
  | 0 => d
  | j+1 => slice (selectPath hh (incoming hh hk d a j) (a j) K hk) (endTime hh)

theorem four_steps {h K : ℝ} (hh : 0<h) (hk : 1≤K) (a : ℕ → Spectrum h) (d : Data)
    (validated : FourBounds hh hk a d) :
    ∃ x : ℕ → Spectrum h,
      picard hh d (x 0)=x 0 ∧
      (∀ j, j<3 → picard hh (slice (x j) (endTime hh)) (x (j+1))=x (j+1)) ∧
      (∀ j, j<4 → ‖encode hk (x j-a j)‖≤budget (j+1)) ∧
      ∀ j, j<4 → ∀ t, ‖encode hk (slice (x j) t-slice (a j) t)‖<6/10^9 := by
  let D := incoming hh hk d a
  let x := fun j => selectPath hh (D j) (a j) K hk
  have start (j : ℕ) : j<4 → ‖encode hk (D j-slice (a j) (startTime hh))‖≤budget j := by
    induction j with
    | zero => exact fun _ => validated.start
    | succ i ih =>
      intro hi
      have prev := selected hh hk (D i) (a i) i (by omega) (ih (by omega)) (validated.step i (by omega))
      change ‖encode hk (slice (x i) (endTime hh)-slice (a (i+1)) (startTime hh))‖≤_
      rw [←validated.seam i (by omega)]
      exact (slice_error hk _ _ _).trans prev.2
  have solved (j : ℕ) (hj : j<4) : picard hh (D j) (x j)=x j ∧ ‖encode hk (x j-a j)‖≤budget (j+1) :=
    selected hh hk _ _ j hj (start j hj) (validated.step j hj)
  refine ⟨x,(solved 0 (by decide)).1,fun j hj => (solved (j+1) (by omega)).1,
    fun j hj => (solved j hj).2,?_⟩
  intro j hj t
  exact ((slice_error hk _ _ t).trans (solved j hj).2).trans_lt (budget_tight _ (by omega))

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.four_steps
