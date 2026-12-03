# Rodada 19 · A árvore de 16 vértices cabe em 24

Todo torneio com pelo menos **24 vértices** contém a árvore de 16 vértices deixada pela rodada 18. A espinha é **h → w → v ← u₂ ← u₁ ← g ← p → c**. Quatro folhas apontam para **h** e as quatro outras arestas são **y → g**, **a → c**, **b → c**, **c → z**. A prova constrói uma aplicação injetiva e preserva cada uma das 15 arestas. A construção da rodada 17 exigia **33** vértices para este exemplo. A cota de Sumner é **30**. [Prova para a árvore inteira](Sumner_RunFamily.lean)

## Um número exato para cada comprimento

Tome o ramo de sete vértices com arestas **p → g**, **y → g**, **p → c**, **a → c**, **b → c**, **c → z**. Prolongue-o pela cadeia dirigida **g → u₁ → … → uᵣ**. A raiz do ramo é a extremidade **uᵣ**, ou **g** quando **r = 0**. O objetivo é encontrar uma cópia com a raiz em um conjunto de posições previamente marcadas.

**Para todo r ≥ 0, o mínimo uniforme é r + 4 marcas**, em torneios com pelo menos **2r + 11** vértices. Há exemplos arbitrariamente grandes que falham com **r + 3** marcas. A prova estabelece a otimalidade do número de marcas. O menor tamanho suficiente do torneio continua indeterminado em geral. [Construção](Sumner_RunBound.lean) · [Contraexemplo e equivalência](Sumner_RunSharp.lean)

| Comprimento r | Marcas suficientes e necessárias | Ordem suficiente do torneio para o ramo |
|---:|---:|---:|
| 1 | 5 | 13 |
| 2 | 6 | 15 |
| 3 | 7 | 17 |
| r | r + 4 | 2r + 11 |

**Por que bastam.** Para passar de comprimento **r − 1** a **r**, se uma marca tem pelo menos **r + 3** predecessores, reservamos essa marca para ser a nova extremidade e aplicamos a hipótese de indução no restante do torneio, marcando seus predecessores. Caso contrário, cada marca tem pelo menos **r + 8** sucessores. Aplicamos o lema da rodada 16 às marcas com todas as arestas invertidas. Ele fornece a cadeia completa a partir de **g** e dois predecessores marcados **p, y** de **g**, fora da cadeia. Depois de excluir a cadeia e esses dois predecessores, ainda há ao menos cinco sucessores livres de **p**. Neles cabe a estrela dirigida **a → c ← b**, **c → z**. A base usa a garantia do ramo sem prolongamento. [Lema da cadeia com vizinhos reservados](../16/Sumner_PathFan.lean) · [Identificação formal dos vértices](Sumner_RunLabels.lean)

**Por que uma marca a menos pode falhar.** Comece com um triângulo dirigido, seguido por um bloco transitivo, com todas as arestas do triângulo apontando para o bloco. Marque o triângulo e os primeiros **r** vértices do bloco. Como **p** e **y** devem ser predecessores distintos de **g**, o vértice **g** fica fora do triângulo. A partir daí cada aresta da cadeia avança estritamente na ordem transitiva. Ao fim de **r** passos a raiz já passou da última marca. Podemos prolongar o bloco transitivo à vontade.

## A árvore inteira

Usamos a ligação de duas arestas **w → v ← uᵣ**, ou sua inversa. O lema da rodada 17 permite colocar **w** em alguma de duas marcas quando a ordem atinge **max(2r + 13, 3(r + 4) + 1) = 3r + 13**. Para **r = 2**, bastam **19**. Reservar o centro **h** e suas quatro folhas leva a **24**. A otimalidade de 24 para a árvore inteira permanece aberta nesta investigação. [Lema da ligação](../17/Sumner_TurnLabels.lean)

Na família geral, há **L** vértices em um trecho dirigido adicional entre o centro e a ligação dupla. O centro tem **A** folhas em sentido oposto à aresta que o liga à cadeia e **B** folhas no mesmo sentido. O total é **n = A + B + L + r + 10**. A cota de Sumner vale sempre que **r ≤ A + B + L + 4**, nas orientações internas descritas acima e com as orientações do centro, do trecho adicional e da ligação dupla livres. A prova fornece ainda a cota mais precisa em função dos graus do centro. [Enunciados em Lean](Sumner_RunFamily.lean)

## Comparação com a literatura e próximo caso

O preprint de Ahmet Tahir Mat, publicado em 30 de novembro de 2026, anuncia a cota **2n − 2** para **todas** as árvores de ordens 14, 15 e 16. Conferimos o enunciado do Teorema 1 no manuscrito. A auditoria desta rodada cobre a nossa prova em Lean. [Preprint e material de reprodução](https://doi.org/10.5281/zenodo.24663659)

Para o exemplo, também há uma comparação mais próxima. Inverta todas as arestas e escolha **v** como raiz. Ela tem grau de entrada zero. As únicas arestas que agora apontam em direção à raiz formam o caminho **z → c → p**. No Lema 15 de Dross e Havet, essa componente contribui **3 + 1 − 2 = 2** para o parâmetro da floresta descendente. Como a árvore tem oito folhas, o lema dá **n + 8 − 1 + 2 = n + 9**, ou **25** para **n = 16**. O cálculo vale também ao prolongar a cadeia no mesmo sentido. A prioridade bibliográfica da cota 24 e do lema das marcas não foi determinada. [Dross e Havet, Lema 15](https://arxiv.org/pdf/1812.05167)

O próximo exemplo conserva o centro e prolonga o ramo para **r = 3**, totalizando **17** vértices. A nossa construção dá **27**, e a aplicação acima do Lema 15 já dá **26**. O alvo é **25**. Para isso, bastaria realizar o ramo com sua ligação dupla em ordem **20**, com **w** em uma de duas marcas. O lema genérico exige **22**, e já provamos que o ramo sozinho exige sete marcas. O ponto a explorar é a orientação entre os candidatos a **u₃** e o restante da cadeia.

## Reprodução

Com Lean 4.8.0, mathlib v4.8.0, Python 3 e C++17, execute a partir da raiz do repositório

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../19/recheck.sh
```

O roteiro recompila os fontes, trata avisos como erros, audita os axiomas dos oito resultados e submete as declarações do projeto ao núcleo do Lean. Uma busca independente verifica a cadeia com seus dois predecessores em todos os **2.131.008** torneios rotulados de ordens 4 a 7. Confere também as raízes do ramo inteiro em 144 torneios, a obstrução em 18 exemplos e as 15 arestas da árvore completa em 130 torneios de ordem 24. [Auditoria](Sumner_Audit19.lean) · [Rechecagem no núcleo](Sumner_Replay19.lean) · [Busca independente](check_run.cpp) · [Registro](verification.log)
