import Soundness.Invariant

variable {G : Grammar} {A : Automaton G}
variable [DecidableEq G.Sym]
variable {input : List G.Terminal} {fuel : Nat}

theorem Interpreter.parseFix_soundness
    (self : Interpreter A)
    (h : A.IncomingConsistent)
    (hinv : self.SoundnessInvariant input)
    (hparse : self.parseFix fuel = Interpreter.ParseResult.accepted) :
    Symbol.NT A.startSymbol →* input := by
  induction fuel generalizing self with
  | zero => simp [Interpreter.parseFix] at hparse
  | succ n ih =>
      have hs := Interpreter.step_invariant self input h hinv
      cases hstep : self.step with
      | progress next =>
          simp [Interpreter.parseFix, hstep] at hparse
          simp [hstep] at hs
          exact ih next hs hparse
      | accept =>
          simp [hstep] at hs
          exact hs
      | fail => simp [Interpreter.parseFix, hstep] at hparse
      | error => simp [Interpreter.parseFix, hstep] at hparse

theorem soundness
    (h : A.IncomingConsistent)
    (hparse : Interpreter.parse A input fuel = Interpreter.ParseResult.accepted) :
    Symbol.NT A.startSymbol →* input := by
  let initial : Interpreter A := { stack := [], input := input }
  have hinv := Interpreter.initial_invariant A input
  exact Interpreter.parseFix_soundness initial h hinv hparse
