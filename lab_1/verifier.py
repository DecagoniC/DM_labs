"""Верификатор доказательств для лабораторной работы №1, вариант 3.

Программа не проверяет истинность формулы. Она принимает строку, если та
является правильно построенной формулой и получается за один шаг из аксиом,
определения или уже принятых формул. Если одного шага недостаточно,
выполняется ограниченный поиск вывода за несколько шагов: найденная цепочка
печатается, а промежуточные формулы добавляются в список выведенных.

Связки: ¬, ∨, ⊃. Импликация левоассоциативна и слабее дизъюнкции:
p⊃q⊃r читается как (p⊃q)⊃r, а p∨q⊃r — как (p∨q)⊃r.
"""

import sys
from dataclasses import dataclass


class ParseError(Exception):
    """Строка не является правильно построенной формулой."""


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Not:
    child: "Formula"


@dataclass(frozen=True)
class Or:
    left: "Formula"
    right: "Formula"


@dataclass(frozen=True)
class Imp:
    left: "Formula"
    right: "Formula"


Formula = Var | Not | Or | Imp

NOT_TOKENS = {"¬", "~", "!"}
OR_TOKENS = {"∨", "|", "\\/"}
IMP_TOKENS = {"⊃", "→", "->", "=>", ">"}


def show(formula: Formula) -> str:
    if isinstance(formula, Var):
        return formula.name
    if isinstance(formula, Not):
        return "¬" + show(formula.child)
    symbol = "∨" if isinstance(formula, Or) else "⊃"
    return "(" + show(formula.left) + symbol + show(formula.right) + ")"


def tokenize(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    index = 0
    while index < len(text):
        char = text[index]
        if char.isspace():
            index += 1
            continue
        two = text[index : index + 2]
        if two in {"->", "=>", "\\/"}:
            kind = "imp" if two in {"->", "=>"} else "or"
            tokens.append((kind, two))
            index += 2
            continue
        if char in NOT_TOKENS:
            tokens.append(("not", char))
            index += 1
            continue
        if char in OR_TOKENS:
            tokens.append(("or", char))
            index += 1
            continue
        if char in IMP_TOKENS:
            tokens.append(("imp", char))
            index += 1
            continue
        if char == "(":
            tokens.append(("lparen", char))
            index += 1
            continue
        if char == ")":
            tokens.append(("rparen", char))
            index += 1
            continue
        if char.isalpha():
            if index + 1 < len(text) and text[index + 1].isalpha():
                raise ParseError
            tokens.append(("var", char))
            index += 1
            continue
        raise ParseError
    return tokens


class Parser:
    def __init__(self, tokens: list[tuple[str, str]]):
        self.tokens = tokens
        self.pos = 0

    def peek(self) -> tuple[str, str] | None:
        if self.pos < len(self.tokens):
            return self.tokens[self.pos]
        return None

    def eat(self, kind: str | None = None) -> tuple[str, str]:
        token = self.peek()
        if token is None or (kind is not None and token[0] != kind):
            raise ParseError
        self.pos += 1
        return token

    def parse(self) -> Formula:
        if not self.tokens:
            raise ParseError
        formula = self.parse_imp()
        if self.peek() is not None:
            raise ParseError
        return formula

    def parse_imp(self) -> Formula:
        left = self.parse_or()
        while self.peek() is not None and self.peek()[0] == "imp":
            self.eat("imp")
            right = self.parse_or()
            left = Imp(left, right)
        return left

    def parse_or(self) -> Formula:
        left = self.parse_not()
        while self.peek() is not None and self.peek()[0] == "or":
            self.eat("or")
            right = self.parse_not()
            left = Or(left, right)
        return left

    def parse_not(self) -> Formula:
        if self.peek() is not None and self.peek()[0] == "not":
            self.eat("not")
            return Not(self.parse_not())
        return self.parse_atom()

    def parse_atom(self) -> Formula:
        token = self.peek()
        if token is None:
            raise ParseError
        if token[0] == "var":
            self.eat("var")
            return Var(token[1])
        if token[0] == "lparen":
            self.eat("lparen")
            formula = self.parse_imp()
            self.eat("rparen")
            return formula
        raise ParseError


def parse(text: str) -> Formula:
    return Parser(tokenize(text)).parse()


AXIOM_TEXTS = [
    "p⊃p∨q",
    "p∨p⊃p",
    "p∨(q∨r)⊃q∨(p∨r)",
    "(q⊃s)⊃(p∨q⊃p∨s)",
    "¬¬p⊃p",
    "(¬q⊃¬p)⊃(p⊃q)",
    "¬p⊃p",
]


def formula_size(formula: Formula) -> int:
    """Число узлов дерева формулы."""
    if isinstance(formula, Var):
        return 1
    if isinstance(formula, Not):
        return 1 + formula_size(formula.child)
    return 1 + formula_size(formula.left) + formula_size(formula.right)


def collect_vars(formula: Formula, found: list[str]) -> None:
    if isinstance(formula, Var):
        if formula.name not in found:
            found.append(formula.name)
        return
    if isinstance(formula, Not):
        collect_vars(formula.child, found)
        return
    collect_vars(formula.left, found)
    collect_vars(formula.right, found)


def substitute(formula: Formula, variable: str, replacement: Formula) -> Formula:
    if isinstance(formula, Var):
        if formula.name == variable:
            return replacement
        return formula
    if isinstance(formula, Not):
        return Not(substitute(formula.child, variable, replacement))
    if isinstance(formula, Or):
        return Or(
            substitute(formula.left, variable, replacement),
            substitute(formula.right, variable, replacement),
        )
    return Imp(
        substitute(formula.left, variable, replacement),
        substitute(formula.right, variable, replacement),
    )


def match_substitution(
    source: Formula, target: Formula, variable: str, box: dict[str, Formula]
) -> bool:
    """Проверяет, что target получается заменой всех вхождений variable в source."""
    if isinstance(source, Var) and source.name == variable:
        previous = box.get("value")
        if previous is None:
            box["value"] = target
            return True
        return previous == target
    if type(source) is not type(target):
        return False
    if isinstance(source, Var) and isinstance(target, Var):
        return source.name == target.name
    if isinstance(source, Not) and isinstance(target, Not):
        return match_substitution(source.child, target.child, variable, box)
    if isinstance(source, (Or, Imp)) and isinstance(target, (Or, Imp)):
        return match_substitution(
            source.left, target.left, variable, box
        ) and match_substitution(source.right, target.right, variable, box)
    return False


def find_beta(source: Formula, target: Formula) -> tuple[str, Formula] | None:
    """Одна подстановка одной переменной. Одновременные подстановки не подходят."""
    if source == target:
        return None
    names: list[str] = []
    collect_vars(source, names)
    for name in names:
        box: dict[str, Formula] = {}
        if not match_substitution(source, target, name, box):
            continue
        replacement = box.get("value")
        if replacement is None or replacement == Var(name):
            continue
        if substitute(source, name, replacement) == target:
            return name, replacement
    return None


def substitute_many(formula: Formula, substitutions: dict[str, Formula]) -> Formula:
    """Одновременная подстановка набора переменных (для схем аксиом)."""
    if isinstance(formula, Var):
        return substitutions.get(formula.name, formula)
    if isinstance(formula, Not):
        return Not(substitute_many(formula.child, substitutions))
    if isinstance(formula, Or):
        return Or(
            substitute_many(formula.left, substitutions),
            substitute_many(formula.right, substitutions),
        )
    return Imp(
        substitute_many(formula.left, substitutions),
        substitute_many(formula.right, substitutions),
    )


def match_variables(
    source: Formula, target: Formula, box: dict[str, Formula]
) -> bool:
    """Сопоставить переменные аксиомы (метапеременные) частям target."""
    if isinstance(source, Var):
        previous = box.get(source.name)
        if previous is None:
            box[source.name] = target
            return True
        return previous == target
    if type(source) is not type(target):
        return False
    if isinstance(source, Not) and isinstance(target, Not):
        return match_variables(source.child, target.child, box)
    if isinstance(source, (Or, Imp)) and isinstance(target, (Or, Imp)):
        return match_variables(
            source.left, target.left, box
        ) and match_variables(source.right, target.right, box)
    return False


def match_axiom_instance(
    axiom: Formula, target: Formula
) -> dict[str, Formula] | None:
    """Подстановки, превращающие схему аксиомы в target (любое число)."""
    if axiom == target:
        return {}
    box: dict[str, Formula] = {}
    if not match_variables(axiom, target, box):
        return None
    if substitute_many(axiom, box) != target:
        return None
    return box


def or_side(inner: Formula) -> Formula:
    return Or(Not(inner), inner)


def imp_side(inner: Formula) -> Formula:
    return Imp(Imp(Not(inner), inner), inner)


def match_or_side(formula: Formula) -> Formula | None:
    if (
        isinstance(formula, Or)
        and isinstance(formula.left, Not)
        and formula.right == formula.left.child
    ):
        return formula.left.child
    return None


def match_imp_side(formula: Formula) -> Formula | None:
    if not isinstance(formula, Imp) or not isinstance(formula.left, Imp):
        return None
    nested = formula.left
    if not isinstance(nested.left, Not):
        return None
    inner = nested.left.child
    if nested.right == inner and formula.right == inner:
        return inner
    return None


def definition_steps(formula: Formula) -> list[tuple[Formula, Formula, bool]]:
    """Одна замена подформулы по определению ¬X∨X = (¬X⊃X)⊃X.

    Третий элемент истинен, если ¬X∨X заменено на (¬X⊃X)⊃X.
    """
    steps: list[tuple[Formula, Formula, bool]] = []
    left_match = match_or_side(formula)
    if left_match is not None:
        steps.append((imp_side(left_match), left_match, True))
    right_match = match_imp_side(formula)
    if right_match is not None:
        steps.append((or_side(right_match), right_match, False))
    if isinstance(formula, Not):
        for child, inner, forward in definition_steps(formula.child):
            steps.append((Not(child), inner, forward))
    elif isinstance(formula, (Or, Imp)):
        kind = type(formula)
        for left, inner, forward in definition_steps(formula.left):
            steps.append((kind(left, formula.right), inner, forward))
        for right, inner, forward in definition_steps(formula.right):
            steps.append((kind(formula.left, right), inner, forward))
    return steps


def describe_axiom_beta(
    axiom: Formula, substitutions: dict[str, Formula], shown: str
) -> str | None:
    names: list[str] = []
    collect_vars(axiom, names)
    items: list[tuple[str, Formula]] = []
    for name in names:
        replacement = substitutions.get(name)
        if replacement is None or replacement == Var(name):
            continue
        items.append((name, replacement))
    if not items:
        return None
    if len(items) == 1:
        name, replacement = items[0]
        return (
            f"Формула {shown} выводима из формулы {show(axiom)} "
            f"по правилу бета с подстановкой формулы {show(replacement)} "
            f"вместо переменной {name}"
        )
    parts = [
        f"формулы {show(replacement)} вместо переменной {name}"
        for name, replacement in items
    ]
    return (
        f"Формула {shown} выводима из формулы {show(axiom)} "
        "по правилу бета с подстановками: " + ", ".join(parts)
    )


def formula_available(
    formula: Formula, axioms: list[Formula], derived: list[Formula]
) -> bool:
    """Формула есть в списке или является подстановочным экземпляром аксиомы."""
    if formula in axioms or formula in derived:
        return True
    return any(
        match_axiom_instance(axiom, formula) is not None for axiom in axioms
    )


def justify(formula: Formula, axioms: list[Formula], derived: list[Formula]) -> str | None:
    shown = show(formula)
    for number, axiom in enumerate(axioms, 1):
        if formula == axiom:
            return f"Формула {shown} является аксиомой {number}"

    # β из аксиомы: за один шаг можно подставить несколько переменных.
    for axiom in axioms:
        substitutions = match_axiom_instance(axiom, formula)
        if substitutions is None:
            continue
        message = describe_axiom_beta(axiom, substitutions, shown)
        if message is not None:
            return message

    # β из выведенной формулы: ровно одна подстановка.
    for source in derived:
        beta = find_beta(source, formula)
        if beta is None:
            continue
        variable, replacement = beta
        return (
            f"Формула {shown} выводима из формулы {show(source)} "
            f"по правилу бета с подстановкой формулы {show(replacement)} "
            f"вместо переменной {variable}"
        )

    sources = [*axioms, *derived]
    for source in sources:
        if isinstance(source, Imp) and source.right == formula:
            if formula_available(source.left, axioms, derived):
                return (
                    f"Формула {shown} выводима из формул {show(source)} и "
                    f"{show(source.left)} по правилу modus ponens"
                )

    for source in sources:
        for result, inner, forward in definition_steps(source):
            if result != formula:
                continue
            left_side = show(or_side(inner))
            right_side = show(imp_side(inner))
            if forward:
                change = f"{left_side} заменено на {right_side}"
            else:
                change = f"{right_side} заменено на {left_side}"
            return (
                f"Формула {shown} выводима из формулы {show(source)} "
                f"заменой по определению: {change}"
            )
    return None


def definition_sources(formula: Formula) -> list[Formula]:
    """Формулы, из которых formula получается одной заменой по определению."""
    sources: list[Formula] = []
    inner = match_or_side(formula)
    if inner is not None:
        sources.append(imp_side(inner))
    inner = match_imp_side(formula)
    if inner is not None:
        sources.append(or_side(inner))
    if isinstance(formula, Not):
        for child in definition_sources(formula.child):
            sources.append(Not(child))
    elif isinstance(formula, (Or, Imp)):
        kind = type(formula)
        for left in definition_sources(formula.left):
            sources.append(kind(left, formula.right))
        for right in definition_sources(formula.right):
            sources.append(kind(formula.left, right))
    # Убираем повторы, сохраняя порядок.
    return list(dict.fromkeys(sources))


def find_derivation(
    formula: Formula,
    axioms: list[Formula],
    derived: list[Formula],
    max_depth: int = 6,
    node_limit: int = 5000,
) -> list[tuple[Formula, str]] | None:
    """Ограниченный поиск вывода formula за несколько шагов.

    Возвращает шаги в порядке вывода: пары (формула, обоснование). Ищет
    в глубину, разворачивая цель назад: modus ponens (в том числе с
    экземплярами аксиом), правило бета и замену по определению.
    """
    available = list(derived)
    steps: list[tuple[Formula, str]] = []
    in_progress: set[Formula] = set()
    node_count = 0

    def add(target: Formula, message: str) -> None:
        available.append(target)
        steps.append((target, message))

    def prove(target: Formula, depth: int) -> bool:
        nonlocal node_count
        node_count += 1
        if node_count > node_limit:
            return False
        if target in available:
            return True
        if depth <= 0 or target in in_progress:
            return False
        in_progress.add(target)
        try:
            message = justify(target, axioms, available)
            if message is not None:
                add(target, message)
                return True

            # Цель как заключение modus ponens: нужна посылка-импликация.
            # Экземпляры аксиом с более конкретной правой частью пробуем первыми.
            candidates: list[Formula] = []
            for axiom in sorted(
                axioms,
                key=lambda item: (
                    formula_size(item.right) if isinstance(item, Imp) else 0
                ),
                reverse=True,
            ):
                if not isinstance(axiom, Imp):
                    continue
                box: dict[str, Formula] = {}
                if not match_variables(axiom.right, target, box):
                    continue
                instance = substitute_many(axiom, box)
                if (
                    isinstance(instance, Imp)
                    and instance.right == target
                    and instance != target
                    and instance not in candidates
                ):
                    candidates.append(instance)

            for instance in candidates:
                mark_available, mark_steps = len(available), len(steps)
                if prove(instance.left, depth - 1) and prove(instance, depth - 1):
                    message = justify(target, axioms, available)
                    if message is not None:
                        add(target, message)
                        return True
                del available[mark_available:]
                del steps[mark_steps:]

            # Цель как заключение уже доступной импликации.
            for source in list(available):
                if not isinstance(source, Imp) or source.right != target:
                    continue
                mark_available, mark_steps = len(available), len(steps)
                if prove(source.left, depth - 1):
                    message = justify(target, axioms, available)
                    if message is not None:
                        add(target, message)
                        return True
                del available[mark_available:]
                del steps[mark_steps:]

            # Цель как результат замены по определению (в обратную сторону).
            for source in definition_sources(target):
                if source in available:
                    continue
                mark_available, mark_steps = len(available), len(steps)
                if prove(source, depth - 1):
                    message = justify(target, axioms, available)
                    if message is not None:
                        add(target, message)
                        return True
                del available[mark_available:]
                del steps[mark_steps:]
            return False
        finally:
            in_progress.discard(target)

    # Итеративное углубление: сначала ищем самые короткие выводы.
    for depth in range(1, max_depth + 1):
        node_count = 0
        available.clear()
        available.extend(derived)
        steps.clear()
        in_progress.clear()
        if prove(formula, depth):
            return steps
    return None


def steps_word(count: int) -> str:
    if count % 10 == 1 and count % 100 != 11:
        return "шаг"
    if count % 10 in (2, 3, 4) and count % 100 not in (12, 13, 14):
        return "шага"
    return "шагов"


def format_derivation(
    formula: Formula, steps: list[tuple[Formula, str]]
) -> str:
    lines = [
        f"Формула {show(formula)} выводима за {len(steps)} "
        f"{steps_word(len(steps))}:"
    ]
    for number, (_, message) in enumerate(steps, 1):
        lines.append(f"  {number}) {message}")
    return "\n".join(lines)


class Verifier:
    def __init__(self) -> None:
        self.axioms = [parse(text) for text in AXIOM_TEXTS]
        self.derived: list[Formula] = []

    def clear(self) -> None:
        """Очистить список выведенных формул; аксиомы остаются."""
        self.derived.clear()

    def submit(self, text: str) -> str:
        try:
            formula = parse(text)
        except ParseError:
            return "Ошибка: строка не является правильно построенной формулой."
        if formula in self.derived:
            return f"Формула {show(formula)} уже есть в списке выведенных формул."
        message = justify(formula, self.axioms, self.derived)
        if message is not None:
            self.derived.append(formula)
            return message

        steps = find_derivation(formula, self.axioms, self.derived)
        if steps is None:
            return (
                f"Формула {show(formula)} не выводима за один шаг и не найдена "
                "в пределах поиска за несколько шагов."
            )
        for intermediate, _ in steps[:-1]:
            if intermediate not in self.derived:
                self.derived.append(intermediate)
        self.derived.append(formula)
        return format_derivation(formula, steps)


def configure_stdio() -> None:
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue
        try:
            reconfigure(encoding="utf-8")
        except Exception:
            pass


def print_axioms(verifier: Verifier) -> None:
    for number, axiom in enumerate(verifier.axioms, 1):
        print(f"  {number}) {show(axiom)}")
    print("  Определение: (¬p∨p) = ((¬p⊃p)⊃p)")


def print_derived(verifier: Verifier) -> None:
    if not verifier.derived:
        print("Список выведенных формул пуст.")
        return
    print("Выведенные формулы:")
    for number, formula in enumerate(verifier.derived, 1):
        print(f"  {number}) {show(formula)}")


BANNER = """\
Верификатор доказательств. Вариант 3.
Связки: ¬ (~, !), ∨ (|, \\/), ⊃ (->, =>, >, →).
Импликация левоассоциативна: p⊃q⊃r означает (p⊃q)⊃r.
Правило бета: из аксиомы — любое число подстановок за шаг,
из выведенной формулы — только одна подстановка за шаг.
При проверке MP экземпляры аксиом считаются доступными.
Если за один шаг формула не выводится, ищется вывод за несколько шагов.
Команды: list — выведенные формулы, clear — очистить список,
         axioms — аксиомы, help — справка, exit — выход.
"""


def main() -> None:
    configure_stdio()
    verifier = Verifier()
    print(BANNER)
    print("Аксиомы:")
    print_axioms(verifier)
    print()
    while True:
        try:
            line = input("> ")
        except EOFError:
            print()
            break
        command = line.strip().lower()
        if command == "":
            print_derived(verifier)
            continue
        if command in {"exit", "quit"}:
            break
        if command == "list":
            print_derived(verifier)
            continue
        if command in {"clear", "reset", "очистить"}:
            verifier.clear()
            print("Список выведенных формул очищен.")
            continue
        if command == "axioms":
            print_axioms(verifier)
            continue
        if command in {"help", "?"}:
            print(BANNER)
            continue
        print(verifier.submit(line))


if __name__ == "__main__":
    main()
