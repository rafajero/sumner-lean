# Rodada 75 · Quais ciclos precisam acompanhar uma cadeia de deslocamento?

O alvo é a conjectura de Sumner, segundo a qual todo torneio de ordem $2n-2$ contém toda árvore orientada de ordem $n\ge2$. Nesta rodada partimos de duas imersões conhecidas do núcleo, $f$ e $g$. A pergunta é quais movimentos de $g$ podemos desfazer conservando suas folhas. A resposta abaixo vale para qualquer relação dirigida do núcleo e do hospedeiro. [Alvo oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Busca por cadeias simples](../73/README.md) · [Ganho de uma folha por posição liberada](../74/README.md)

## Critério exato

Suponha que a imagem de $g$ perde exatamente uma posição $x$ da imagem de $f$ e ganha uma posição $z$. Acrescente um rótulo auxiliar que ocupa $z$ em $f$ e $x$ em $g$. As duas aplicações ampliadas têm a mesma imagem, portanto determinam uma permutação dos rótulos. A órbita que contém o rótulo auxiliar representa a cadeia aberta. As outras órbitas são ciclos, incluindo os rótulos que ficam parados. A construção parte das aplicações originais e das duas diferenças de conjuntos. [Permutação, componentes e extremidades](Sumner_OneSiteCycles.lean)

Escolher um componente significa usar nele as imagens de $g$. Nos componentes restantes usamos as imagens de $f$. Para cada aresta do núcleo entre componentes distintos $A,B$, teste as duas escolhas mistas. Se usar $g$ em $A$ e $f$ em $B$ quebra essa aresta orientada, registre a implicação $A\Rightarrow B$. Teste também a atribuição inversa.

1. Uma escolha preserva todas as arestas **se e somente se** respeita todas as implicações. O teste considera os dois sentidos em que uma aresta pode cruzar a fronteira.
2. Partindo da cadeia aberta, siga as implicações até não encontrar mais componentes. O conjunto alcançado é **o menor por inclusão** entre todas as escolhas legais que mantêm a cadeia. Todos os ciclos fora dele podem ser desfeitos simultaneamente. A cadeia sozinha funciona exatamente quando dela não sai nenhuma implicação para outro componente. [Equivalência, mínimo e cadeia isolada](Sumner_CycleImplications.lean)
3. Cada escolha por componentes é injetiva. Manter a cadeia produz exatamente a imagem ocupada por $g$. Se os pais das folhas têm as mesmas imagens em $f$ e $g$, cada folha rotulada conserva **exatamente** o conjunto de posições admissíveis que tinha em $g$. Assim, o mesmo emparelhamento pode ser usado, inclusive se for parcial. Esses resultados estão reunidos em `OneSite.minimal_repair`. [Igualdade dos conjuntos de posições das folhas](Sumner_OneSiteCycles.lean)
4. Mesmo que se permita escolher a imagem antiga ou nova **vértice a vértice**, toda colocação injetiva com a imagem ocupada por $g$ já equivale a uma escolha por componentes inteiros. `OneSite.repair_iff` caracteriza todas as colocações desse tipo que preservam as arestas. [Recíproca em Lean](Sumner_CycleChoices.lean)

O mínimo é relativo ao par $f,g$. Um componente ser necessário para esse par deixa aberta a possibilidade de outra imersão-alvo do mesmo torneio. Para a redução de Sumner ainda falta encontrar, a partir de uma situação deficiente, uma troca que melhore o emparelhamento. [Hipótese residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## Verificação

Usamos `EqvGen.Setoid`, `Equiv.ofInjective` e `Relation.ReflTransGen` da Mathlib 4.8, além do conjunto de candidatos de cada folha já formalizado nas rodadas 71–72. Consultamos o alvo e a redução oficiais, os registros 73–74 e as contribuições abertas do repositório público. A decomposição em uma cadeia e ciclos é clássica. A formalização aqui relaciona essa decomposição às arestas orientadas do núcleo e à preservação do emparelhamento. [Fecho por equivalência](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Init/Data/Quot.lean) · [Relações](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Logic/Relation.lean) · [Folhas rotuladas](../71/Sumner_LeafHall.lean)

Uma verificação independente em Python comparou a regra das implicações com todas as escolhas vértice a vértice. Nos 1.024 torneios rotulados de ordem cinco, testamos as oito orientações de um caminho de quatro vértices, a colocação inicial em 0–3 e os 24 mapas-alvo com imagem 1–4. Entre 3.328 pares legais, 320 exigem um ciclo para aquele par. Um segundo exemplo em sete vértices verifica uma dependência indireta na qual a cadeia força um ciclo e este força outro. Esses testes verificam o mecanismo do lema e não impõem déficit de Hall. [Enumeração](verify_cycles.py)

Lean 4.8.0 compilou os três módulos. A auditoria de 18 resultados aceitou somente axiomas padrão e o kernel revalidou 54 declarações. [Auditoria](Sumner_Audit75.lean) · [Revalidação](Sumner_Replay75.lean) · [Log](verification.log)

```sh
python rodadas/34/verify.py rodadas/75 --cached
python rodadas/75/verify_cycles.py
```

A próxima questão é se existe uma colocação de déficit um em que toda troca de uma posição que completa as folhas com os pais fixos exige pelo menos um ciclo. Para certificar esse fenômeno, é preciso excluir também os outros destinos e as demais imersões-alvo admissíveis.
