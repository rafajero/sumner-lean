# Rodada 14 · Quantas posições possíveis para g bastam quando g também tem folhas?

No ramo da rodada 13 há duas arestas **p → c** e **p → g**. Em **c**, há **i** folhas de entrada e **k** folhas de saída. Agora acrescentamos a **g** outras **r** folhas de entrada e **s** de saída. Todos os vértices que representam a árvore são distintos. Marcar vértices do torneio restringe a imagem de **g** a um conjunto escolhido antes de procurar a cópia.

## Número exato de marcas

Para cada quádrupla fixa de inteiros não negativos **i, k, r, s**, o menor número de marcas que garante uma cópia em todo torneio suficientemente grande é

**q = 2r + 2 + max(2s − 1, 0).**

O limiar do número de marcas independe de **i** e **k**. O tamanho suficiente do torneio pode depender dos quatro parâmetros. Na formalização, a garantia vale para *todo* conjunto com pelo menos **q** marcas. Com **q − 1** marcas há contraexemplos arbitrariamente grandes. [Teorema exact_mark_count](Sumner_AttachmentSharp.lean)

| Folhas adicionais em g | Número mínimo de marcas |
|---|---:|
| Nenhuma | 2 |
| Uma folha que aponta para g | 4 |
| Uma folha para a qual g aponta | 3 |
| Uma de cada sentido | 5 |

## Por que aparecem esses números?

**Necessidade.** Acima de um torneio de tamanho arbitrário, coloque um torneio regular de ordem **2r + 1**. Abaixo, coloque outro regular de ordem **2s − 1** quando **s > 0**. Entre blocos, todas as arestas apontam para baixo. Marque todos os vértices dos dois blocos regulares. Cada marca superior tem apenas **r** predecessores. Seriam necessários **r + 1**, contando o pai **p**. Cada marca inferior tem apenas **s − 1** sucessores. Assim todas as **q − 1** marcas falham, qualquer que seja o tamanho do bloco intermediário.

**Suficiência.** Escreva **K = 1 + max(2i − 1, 0) + max(2k − 1, 0)**. Pelo lema de graus da rodada 9, qualquer conjunto de pelo menos **K** vértices já contém um centro **c** com **i** predecessores e **k** sucessores dentro do conjunto. Escolha **q** marcas e um conjunto **X** disjunto com pelo menos **r + s + 3K − 1** vértices.

1. Se pelo menos **2r + 2** marcas vencem **K + s** ou mais vértices de **X**, uma dessas marcas, **g**, recebe arestas de pelo menos **r + 1** das outras. Use uma como pai **p** e as demais como folhas de entrada. Reserve em **X** as **s** folhas de saída de **g**. Ainda sobram pelo menos **K** sucessores de **p** em **X** para acomodar **c** e suas folhas.
2. Caso contrário, há mais de **max(2s − 1, 0)** marcas que vencem menos de **K + s** elementos de **X**. Entre elas existe **g** com **s** sucessores, que fornecem as folhas de saída. Em **X**, esse **g** tem pelo menos **r + 2K** predecessores. Reserve **r** deles como folhas de entrada. Entre os demais, por média de graus, há um pai **p** com pelo menos **K** sucessores. A aresta **p → g** já está garantida e podemos acomodar **c** e suas folhas entre esses sucessores.

Essa construção dá a ordem suficiente **q + r + s + 3K − 1**. [Construção e escolha dos vértices](Sumner_Attachment.lean)

## Teste de ordem finita

Voltamos ao exemplo com **i = 2**, **k = 1** e uma folha adicional em **g**. A árvore tem sete vértices.

| Orientação da folha adicional | Marcas em g | Intervalo provado em Lean para a menor ordem suficiente |
|---|---:|---:|
| Entrada | 4 | 8 a 9 |
| Saída | 3 | 9 a 18 |

O limite superior **9** para quatro marcas funciona nos dois sentidos. Dentro de quatro marcas há um vértice **z** que vence duas outras, e também há um vértice que perde para duas outras. Reservando **z** como folha, ficam duas marcas compatíveis com sua orientação. A rodada 13 então fornece o ramo no restante do torneio. Com três marcas de saída, o limite superior **18** vem da construção geral.

Os limites inferiores têm testemunhas explícitas. Há um torneio de ordem **7** com **cinco** marcas simultaneamente impossíveis para a folha de entrada. Há um torneio de ordem **8** com **três** marcas simultaneamente impossíveis para a folha de saída. O Lean verifica todas as orientações dessas duas matrizes e a impossibilidade de realizar as cópias marcadas. [Contraexemplos](Sumner_AttachmentExamples.lean)

A enumeração independente encontrou, entre todos os torneios de ordem oito, um mínimo de **cinco** posições válidas para **g** em cada orientação. Isso sugere fechar o intervalo da entrada em **8**. O próximo teste para a saída é saber se **9** já basta para três marcas. O programa percorre um representante de cada classe de isomorfismo em **n − 1** vértices e acrescenta todas as orientações das arestas do último vértice. Esses dados computacionais aparecem separadamente das demonstrações formais. [Enumeração em C++](check_marks.cpp)

## Verificação

Recompilação das dependências das rodadas 9 e 13, avisos tratados como erros, auditoria de axiomas e rechecagem pelo núcleo. Os contraexemplos finitos usam a redução comum de Lean. O script rejeita axiomas adicionais, declarações inseguras e definições parciais no conjunto rechecado. [Registro de verificação](verification.log)

Para reproduzir, use Lean 4.8.0, mathlib v4.8.0, Python 3 e GCC ou Clang com C++17. A partir da raiz do repositório:

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../14/recheck.sh
```

A conjectura geral de Sumner seguia aberta na consulta de 3 de dezembro de 2026. O teorema desta rodada trata de posições prescritas para um vértice de uma família de árvores. Aproveita a nota comunitária **#1065024** para o lema de graus e a rodada 13, nota **#1115241**, para o argumento com quatro marcas. A busca bibliográfica desta rodada não estabeleceu prioridade para a fórmula. [Problema no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)
