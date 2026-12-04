# Rodada 39 · Dois pivôs adjacentes e as primeiras exceções de ordem 12

O alvo continua sendo a cota de Sumner, $2n-2$, para toda árvore orientada de ordem $n\ge2$. Formalizamos um lema geral para uma aresta marcada e demonstramos, sem hipóteses adicionais sobre o torneio, a cota **22** para duas das 15 árvores de ordem 12 que escaparam aos critérios anteriores. São a primeira árvore da tabela e sua orientação inversa. As 13 restantes continuam abertas para os certificados deste projeto. [Aplicações rotuladas](Sumner_AdjacentResidual.lean) · [Dados originais](../38/shallow_witnesses.csv)

## Lema formalizado

Fixe uma aresta $x\to y$ do torneio. Ao remover a aresta e os dois pivôs da árvore, agrupe as componentes por pivô e sentido de ligação. Cada uma das quatro florestas tem um limite de universalidade conhecido. Para cada subconjunto dos quatro grupos, a união das vizinhanças correspondentes, excluídos os dois pivôs, deve ter pelo menos a soma dos respectivos limites. São 16 subconjuntos, incluindo o vazio.

A versão finita do teorema de Hall na Mathlib escolhe todas as reservas disjuntas ao mesmo tempo. Cada floresta se imerge no subtorneio induzido pela sua reserva. A injetividade e a preservação das arestas incluem as ligações aos pivôs. O teorema rotulado garante em particular que os dois vértices especificados da árvore vão exatamente para $x$ e $y$. Trata-se da versão estática. Mat também considera reservas adaptativas, que reaproveitam a diferença entre o tamanho reservado e o ocupado. [Lema e transferência para os rótulos originais](Sumner_AdjacentHall.lean) · [Mat, seção sobre pivôs adjacentes](https://doi.org/10.5281/zenodo.24663659)

## Como a primeira árvore cabe em 22 vértices

A raiz 0 recebe quatro folhas e aponta para 1 e 2. O vértice 1 envia para três folhas e o vértice 2 envia para duas. Os pivôs fixados são 0 e 1. Os limites das quatro florestas, na ordem entrada e saída de 0, entrada e saída de 1, são **4, 4, 0 e 3**. A floresta de saída de 0 precisa de espaço para realizar uma estrela de duas folhas. [Provas dos limites das florestas e das alternativas com um pivô](Sumner_ResidualPieces.lean)

Em um torneio de ordem 22, caso algum vértice tenha grau de saída de 0 a 2 ou de 3 a 6, usamos respectivamente o pivô 10 ou 1. Agora todos os graus de saída são pelo menos 7. O lema dos graus fornece um vértice $x$ com ao menos quatro predecessores e sete sucessores. Com oito ou mais sucessores, ele realiza o pivô 0 sozinho. Resta o caso de grau de saída exatamente 7. Escolha qualquer sucessor $y$. O vértice $x$ tem 14 predecessores e seis sucessores além de $y$. O vértice $y$ tem pelo menos sete sucessores, todos distintos de $x$. Podemos reservar quatro vagas entre os seis sucessores de $x$, três entre os sucessores de $y$ e finalmente quatro entre os predecessores de $x$. A auditoria confere em Lean as desigualdades de Hall, a imersão e a igualdade das imagens dos dois pivôs. A inversão global dá a outra árvore com os rótulos originais.

## Verificação e próxima lacuna

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../39` e `python3 ../39/check_labels.py`. O segundo comando compara as 11 setas de cada árvore com a tabela do censo. O Lean 4.8.0 verificou os axiomas de sete teoremas e revalidou 1.563 declarações pelo núcleo. Apareceram apenas `propext`, `Classical.choice` e `Quot.sound`. [Auditoria](Sumner_Audit39.lean) · [Log](verification.log)

O próximo alvo é a terceira exceção na ordem da tabela, com quatro vértices internos. Os únicos graus de saída que escapam aos intervalos testados são 10 e 11. Assim, o obstáculo específico é imergi-la em qualquer torneio de ordem 22 em que todos os graus sejam 10 ou 11. A verificação de uma imersão em apenas um torneio com esses graus seria insuficiente.

Registro no Left to Solve como [nota pública 1233744](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1233743).
