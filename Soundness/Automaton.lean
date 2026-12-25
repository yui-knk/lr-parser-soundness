import Soundness.Grammar

inductive State (NonInitState : Type) where
  | init
  | nonInit (s : NonInitState)
  deriving DecidableEq, Repr

inductive Action (NonInitState ProductionId : Type) where
  | shift (s : NonInitState)
  | reduce (p : ProductionId)
  | accept
  | fail
  deriving DecidableEq, Repr

structure Automaton (G : Grammar) where
  NonInitState : Type
  startSymbol : G.NonTerminal
  incoming : NonInitState → G.Sym
  actionTable : State NonInitState → Option G.Terminal →
    Action NonInitState G.ProductionId
  gotoTable : State NonInitState → G.NonTerminal → Option NonInitState

def Automaton.IncomingConsistent {G : Grammar} (A : Automaton G) : Prop :=
  (∀ (state : State A.NonInitState)
     (t : G.Terminal)
     (s : A.NonInitState),
    A.actionTable state (some t) = Action.shift s →
    A.incoming s = Symbol.T t) ∧
  (∀ (state : State A.NonInitState)
     (nt : G.NonTerminal)
     (s : A.NonInitState),
    A.gotoTable state nt = some s →
    A.incoming s = Symbol.NT nt)
