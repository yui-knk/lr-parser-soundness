import Soundness.Interpreter
import Soundness.Invariant
import Soundness.Theorem

-- Grammar

inductive Terminal where
  | number -- NUMBER
  | plus   -- '+'
  | times  -- '*'
  | lparen -- '('
  | rparen -- ')'
  | nl     -- NL
  deriving DecidableEq, Repr

inductive NonTerminal where
  | line
  | expr
  | term
  | factor
  deriving DecidableEq, Repr

inductive ProductionId where
  | r1 | r2 | r3 | r4 | r5 | r6 | r7
  deriving DecidableEq, Repr

open Symbol (T NT)
open ProductionId NonTerminal

abbrev G : Grammar where
  Terminal := Terminal
  NonTerminal := NonTerminal
  ProductionId := ProductionId
  prod
    | r1 => ⟨line,   [T Terminal.nl, NT expr]⟩                         -- line   → expr NL
    | r2 => ⟨expr,   [NT term, T Terminal.plus, NT expr]⟩             -- expr   → expr '+' term
    | r3 => ⟨expr,   [NT term]⟩                                       -- expr   → term
    | r4 => ⟨term,   [NT factor, T Terminal.times, NT term]⟩          -- term   → term '*' factor
    | r5 => ⟨term,   [NT factor]⟩                                     -- term   → factor
    | r6 => ⟨factor, [T Terminal.number]⟩                              -- factor → NUMBER
    | r7 => ⟨factor, [T Terminal.rparen, NT expr, T Terminal.lparen]⟩  -- factor → '(' expr ')'

def plus : G.Sym := T Terminal.plus

#eval plus
-- Symbol.T (Terminal.plus)

#eval G.prod r2
-- { lhs := NonTerminal.expr,
--   rhsRev := [Symbol.NT (NonTerminal.term),
--              Symbol.T (Terminal.plus),
--              Symbol.NT (NonTerminal.expr)] }

-- Automaton

inductive NonInitState where
  | s1 | s2 | s3 | s4 | s5 | s6 | s7
  | s8 | s9 | s10 | s11 | s12 | s13
  deriving DecidableEq, Repr

open NonInitState
open State (init nonInit)
open Action (shift reduce accept fail)

def A : Automaton G where
  NonInitState := NonInitState
  startSymbol := line

  incoming
    | s1  => T Terminal.number
    | s2  => T Terminal.lparen
    | s3  => NT line
    | s4  => NT expr
    | s5  => NT term
    | s6  => NT factor
    | s7  => NT expr
    | s8  => T Terminal.nl
    | s9  => T Terminal.plus
    | s10 => T Terminal.times
    | s11 => T Terminal.rparen
    | s12 => NT term
    | s13 => NT factor

  actionTable
    | init,        some Terminal.number => shift s1
    | init,        some Terminal.lparen => shift s2
    | nonInit s1,  some Terminal.plus   => reduce r6
    | nonInit s1,  some Terminal.times  => reduce r6
    | nonInit s1,  some Terminal.rparen => reduce r6
    | nonInit s1,  some Terminal.nl     => reduce r6
    | nonInit s2,  some Terminal.number => shift s1
    | nonInit s2,  some Terminal.lparen => shift s2
    | nonInit s3,  _                    => accept
    | nonInit s4,  some Terminal.plus   => shift s9
    | nonInit s4,  some Terminal.nl     => shift s8
    | nonInit s5,  some Terminal.plus   => reduce r3
    | nonInit s5,  some Terminal.times  => shift s10
    | nonInit s5,  some Terminal.rparen => reduce r3
    | nonInit s5,  some Terminal.nl     => reduce r3
    | nonInit s6,  some Terminal.plus   => reduce r5
    | nonInit s6,  some Terminal.times  => reduce r5
    | nonInit s6,  some Terminal.rparen => reduce r5
    | nonInit s6,  some Terminal.nl     => reduce r5
    | nonInit s7,  some Terminal.plus   => shift s9
    | nonInit s7,  some Terminal.rparen => shift s11
    | nonInit s8,  _                    => reduce r1
    | nonInit s9,  some Terminal.number => shift s1
    | nonInit s9,  some Terminal.lparen => shift s2
    | nonInit s10, some Terminal.number => shift s1
    | nonInit s10, some Terminal.lparen => shift s2
    | nonInit s11, some Terminal.plus   => reduce r7
    | nonInit s11, some Terminal.times  => reduce r7
    | nonInit s11, some Terminal.rparen => reduce r7
    | nonInit s11, some Terminal.nl     => reduce r7
    | nonInit s12, some Terminal.plus   => reduce r2
    | nonInit s12, some Terminal.times  => shift s10
    | nonInit s12, some Terminal.rparen => reduce r2
    | nonInit s12, some Terminal.nl     => reduce r2
    | nonInit s13, some Terminal.plus   => reduce r4
    | nonInit s13, some Terminal.times  => reduce r4
    | nonInit s13, some Terminal.rparen => reduce r4
    | nonInit s13, some Terminal.nl     => reduce r4
    | _,           _                    => fail

  gotoTable
    | init,        line   => some s3
    | init,        expr   => some s4
    | init,        term   => some s5
    | init,        factor => some s6
    | nonInit s2,  expr   => some s7
    | nonInit s2,  term   => some s5
    | nonInit s2,  factor => some s6
    | nonInit s9,  term   => some s12
    | nonInit s9,  factor => some s6
    | nonInit s10, factor => some s13
    | _,           _      => none


theorem incoming_consistent : A.IncomingConsistent := by
  apply And.intro
  . intro state t s hshift
    cases state with
    | init => cases t <;> cases hshift <;> rfl
    | nonInit q => cases q <;> cases t <;> cases hshift <;> rfl
  . intro state nt s hgoto
    cases state with
    | init => cases nt <;> cases hgoto <;> rfl
    | nonInit q => cases q <;> cases nt <;> cases hgoto <;> rfl

theorem example_soundness
    (input : List G.Terminal)
    (fuel : Nat)
    (hparse : Interpreter.parse A input fuel = Interpreter.ParseResult.accepted) :
    Symbol.NT A.startSymbol →* input := by
  exact soundness incoming_consistent hparse

-- Interpreter
open Terminal (number nl)

-- 1 + 2 NL
#eval Interpreter.parse A [number, Terminal.plus, number, nl] 12
-- Interpreter.ParseResult.accepted

-- + 1 NL
#eval Interpreter.parse A [Terminal.plus, number, nl] 12
-- Interpreter.ParseResult.rejected

-- 1 NL 2
#eval Interpreter.parse A [number, nl, number] 12
-- Interpreter.ParseResult.rejected

-- 1 + 2 NL (fuel不足)
#eval Interpreter.parse A [number, Terminal.plus, number, nl] 11
-- Interpreter.ParseResult.timeout

-- Derives / DerivesList

-- NUMBER →* NUMBER
theorem numberDerives : (T Terminal.number : G.Sym) →* [Terminal.number] :=
  Derives.terminal (G := G) Terminal.number

-- [] →* []
theorem nilDerives : ([] : List G.Sym) →* [] :=
  DerivesList.nil (G := G)

-- [NUMBER] →* [NUMBER]
theorem numberListDerives : ([T Terminal.number] : List G.Sym) →* [Terminal.number] :=
  DerivesList.cons (G := G)
    (T Terminal.number) [] [Terminal.number] []
    numberDerives nilDerives

-- factor →* NUMBER
theorem factorDerives : (NT factor : G.Sym) →* [Terminal.number] :=
  Derives.nonterminal (G := G) r6 [Terminal.number] numberListDerives

-- [factor] →* [NUMBER]
theorem factorListDerives : ([NT factor] : List G.Sym) →* [Terminal.number] :=
  DerivesList.cons (G := G)
    (NT factor) [] [Terminal.number] []
    factorDerives nilDerives

-- term →* NUMBER
theorem termDerives : (NT term : G.Sym) →* [Terminal.number] :=
  Derives.nonterminal (G := G) r5 [Terminal.number] factorListDerives

-- StackDerives
-- 1 * 2 NL

-- [] ⇒ []
theorem emptyStackDerives : ([] : List A.NonInitState) ⇒ [] :=
  StackDerives.nil (A := A)

-- [s5] ⇒ [NUMBER]
theorem termStackDerives : ([s5] : List A.NonInitState) ⇒ [number] :=
  StackDerives.cons (A := A)
    [] s5 [] [number]
    emptyStackDerives termDerives

-- [s5, s10] ⇒ [NUMBER, '*']
theorem termTimesStackDerives :
    ([s5, s10] : List A.NonInitState).reverse ⇒ [number, Terminal.times] :=
  StackDerives.cons (A := A)
    [s5] s10 [number] [Terminal.times]
    termStackDerives (Derives.terminal (G := G) Terminal.times)

-- [s5, s10, s13] ⇒ [NUMBER, '*', NUMBER]
theorem termTimesFactorStackDerives :
    ([s5, s10, s13] : List A.NonInitState).reverse ⇒
      [number, Terminal.times, number] :=
    StackDerives.cons (A := A)
      [s5, s10].reverse s13 [number, Terminal.times] [number]
      termTimesStackDerives factorDerives

-- SoundnessInvariant

def beforeReduceR4 : Interpreter A where
  stack := [s5, s10, s13].reverse
  input := [nl]

theorem beforeReduceR4Invariant :
    beforeReduceR4.SoundnessInvariant [number, Terminal.times, number, nl] :=
  Exists.intro
    [number, Terminal.times, number]
    (And.intro
      termTimesFactorStackDerives
      (Eq.refl ([number, Terminal.times, number] ++ [nl])))
