"""Give the kernel short names for two long operations during this check.

The original function bodies become ordinary helpers. Each Spec is filled
in the same input, with a reflexivity proof of its defining equation.
"""
from pathlib import Path
from bounded import EX


def separate(path, library, name, helper, args, result, params, laws, proofs):
    src = (EX / path).read_text()
    module = f'Library {library} {{'
    head = f'  fn {name}({args}): {result}'
    if src.count(module) != 1 or src.count(head + ' {') != 1:
        raise ValueError(f'expected one definition of {library}.{name}')
    src = src.replace(module, f'Spec {library} {{')
    src = src.replace(head, f"""{head};
  law {name}Is({args}): {name}({params}) == {helper}({params});
{laws}
  fn {helper}({args}): {result}""")
    return src + f"""
Impl Concrete{library} : {library} {{
  fn {name}({params}) {{ {helper}({params}) }}
}}
Proof Concrete{library}Right : {library} for Concrete{library} {{
  law {name}Is({params}) {{ refl }}
{proofs}
}}
"""


def arithmetic(folder):
    word = separate(
        'Word/Word.yuta', 'Word', 'addU64', 'ripple',
        'x: U64, y: U64, c: Bit', '(Bit, U64)', 'x, y, c',
        '''  law emptyWord: less(0, 1) == 1;
  law strictZero: less(0, 0) == 0;''',
        '''  law emptyWord { refl }
  law strictZero { refl }''')
    decimal = separate(
        'Tool/Decimal.yuta', 'Decimal', 'ten', 'longDivision',
        'x: U64', '(U64, Ten)', 'x',
        '''  fn quo(x: U64): U64 { let (q, r) = ten(x); q }
  fn rem(x: U64): Ten { let (q, r) = ten(x); r }
  fn down(n: N, x: U64): U64 { match n { 0 => x; S(i) => down(i, quo(x)); } }
  law topDown: down(20, 18446744073709551615) == 0;
  law topPair: (quo(18446744073709551615) == 1844674407370955161, rem(18446744073709551615) == 5);''',
        '''  law topDown { refl }
  law topPair { (refl, refl) }''')
    w, d = Path(folder) / 'Word.yuta', Path(folder) / 'Decimal.yuta'
    w.write_text(word)
    d.write_text(decimal)
    return w, 'Word/Bytes.yuta', d
