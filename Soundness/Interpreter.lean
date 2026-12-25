import Soundness.Automaton

structure Interpreter {G : Grammar} (A : Automaton G) where
  stack : List A.NonInitState
  input : List G.Terminal

namespace Interpreter

variable {G : Grammar} {A : Automaton G}

inductive StepResult (A : Automaton G) where
  | progress (next : Interpreter A)
  | accept
  | fail   -- 構文エラー
  | error  -- 内部エラー

inductive ParseResult where
  | accepted
  | rejected  -- 構文エラー
  | error     -- 内部エラー
  | timeout   -- 実行ステップ数の上限に達した
  deriving DecidableEq, Repr

def currentState (self : Interpreter A) : State A.NonInitState :=
  match self.stack with
  | [] => State.init
  | s :: _ => State.nonInit s

variable [DecidableEq G.Sym]

def pop (self : Interpreter A) (symbols : List G.Sym) : Option (Interpreter A) :=
  match symbols with
  | [] => some self
  | x :: xs =>
      match self.stack with
      | [] => none
      | s :: rest =>
          if A.incoming s = x then
            pop { self with stack := rest } xs
          else
            none

def reduceStep (self : Interpreter A) (p : G.ProductionId) : StepResult A :=
  let rule := G.prod p
  match self.pop rule.rhsRev with
  | none => StepResult.error
  | some afterPop =>
      match A.gotoTable afterPop.currentState rule.lhs with
      | none => StepResult.error
      | some s =>
          StepResult.progress { afterPop with stack := s :: afterPop.stack }

def step (self : Interpreter A) : StepResult A :=
  match A.actionTable self.currentState self.input.head? with
  | Action.shift s =>
      match self.input with
      | [] => StepResult.error
      | _ :: rest =>
          StepResult.progress { stack := s :: self.stack, input := rest }
  | Action.reduce p => self.reduceStep p
  | Action.accept =>
      match self.stack with
      | [s] =>
          if A.incoming s = Symbol.NT A.startSymbol then
            if self.input.isEmpty then StepResult.accept else StepResult.fail
          else StepResult.error
      | _ => StepResult.error
  | Action.fail => StepResult.fail

def parseFix (self : Interpreter A) (fuel : Nat) : ParseResult :=
  match fuel with
  | 0 => ParseResult.timeout
  | n + 1 =>
      match self.step with
      | StepResult.progress next => parseFix next n
      | StepResult.accept => ParseResult.accepted
      | StepResult.fail => ParseResult.rejected
      | StepResult.error => ParseResult.error

def parse (A : Automaton G) (input : List G.Terminal) (fuel : Nat) : ParseResult :=
  let initial : Interpreter A := { stack := [], input := input }
  initial.parseFix fuel

end Interpreter
