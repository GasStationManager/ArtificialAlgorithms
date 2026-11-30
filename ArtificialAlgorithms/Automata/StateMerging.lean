/-
Codex generated this example from a request to verify a four-state to two-state
DFA compression. It wrote a checker for a supplied state map, proved the run
invariant by induction on the input word, and checked the concrete examples
with Lean's kernel evaluator. The source was written for this contribution.
-/
import Init.Data.List.FinRange

namespace ArtificialAlgorithms.StateMerging

/-- A DFA with states and input symbols numbered from zero. -/
structure DFA (alphabetSize stateCount : Nat) where
  start : Fin stateCount
  step : Fin stateCount → Fin alphabetSize → Fin stateCount
  accepting : Fin stateCount → Bool

def DFA.runFrom {alphabetSize stateCount : Nat} (dfa : DFA alphabetSize stateCount) :
    Fin stateCount → List (Fin alphabetSize) → Fin stateCount
  | state, [] => state
  | state, symbol :: rest => dfa.runFrom (dfa.step state symbol) rest

def DFA.accepts {alphabetSize stateCount : Nat} (dfa : DFA alphabetSize stateCount)
    (word : List (Fin alphabetSize)) : Bool :=
  dfa.accepting (dfa.runFrom dfa.start word)

variable {alphabetSize sourceCount targetCount : Nat}
variable (source : DFA alphabetSize sourceCount) (target : DFA alphabetSize targetCount)
variable (project : Fin sourceCount → Fin targetCount)

/-- Check whether a proposed state map preserves the start, acceptance, and transitions. -/
def checkMerge : Bool :=
  (project source.start == target.start) &&
    (List.finRange sourceCount).all (fun state =>
      (source.accepting state == target.accepting (project state)) &&
        (List.finRange alphabetSize).all (fun symbol =>
          project (source.step state symbol) == target.step (project state) symbol))

theorem checkMerge_eq_true_iff :
    checkMerge source target project = true ↔
      project source.start = target.start ∧
        ∀ state, source.accepting state = target.accepting (project state) ∧
          ∀ symbol, project (source.step state symbol) = target.step (project state) symbol := by
  simp [checkMerge, List.mem_finRange]

private theorem project_runFrom
    (stepPreserved : ∀ state symbol,
      project (source.step state symbol) = target.step (project state) symbol)
    (state : Fin sourceCount) (word : List (Fin alphabetSize)) :
    project (source.runFrom state word) = target.runFrom (project state) word := by
  induction word generalizing state with
  | nil => rfl
  | cons symbol rest ih =>
    simpa only [DFA.runFrom, stepPreserved] using ih (source.step state symbol)

/-- A passing check guarantees identical acceptance for every input word. -/
theorem checkMerge_sound (checked : checkMerge source target project = true)
    (word : List (Fin alphabetSize)) : source.accepts word = target.accepts word := by
  obtain ⟨start, preserved⟩ := (checkMerge_eq_true_iff source target project).mp checked
  have run := project_runFrom source target project (fun state => (preserved state).2)
    source.start word
  unfold DFA.accepts
  rw [(preserved _).1, run, start]

/-- Count ones modulo four and accept residues zero and two. -/
def modFour : DFA 2 4 where
  start := 0
  step state symbol := if symbol == 1 then state + 1 else state
  accepting state := state.val % 2 == 0

/-- Count ones modulo two and accept residue zero. -/
def modTwo : DFA 2 2 where
  start := 0
  step state symbol := if symbol == 1 then state + 1 else state
  accepting state := state == 0

def parityState (state : Fin 4) : Fin 2 :=
  ⟨state.val % 2, Nat.mod_lt _ (by decide)⟩

theorem parity_accepts_eq (word : List (Fin 2)) : modFour.accepts word = modTwo.accepts word :=
  checkMerge_sound modFour modTwo parityState (by decide) word

-- The same map fails if the proposed smaller automaton never changes state.
example : checkMerge modFour { modTwo with step := fun state _ => state } parityState = false := by
  decide

end ArtificialAlgorithms.StateMerging
