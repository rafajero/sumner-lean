# Rodada 21 · A árvore de 18 vértices cabe em 23

Todo torneio com pelo menos **23 vértices** contém a árvore de 18 vértices deixada na rodada 20. A meta era 26. Também baixamos de **24 para 22** a cota para a árvore anterior, de 17 vértices. Ambas as afirmações são universais e foram verificadas em Lean. Os menores valores possíveis para esses dois exemplos continuam por determinar. [Prova para 18 vértices](Sumner_LeafyBend.lean) · [Prova para 17 vértices](Sumner_LeafyExamples.lean)

## Uma família com folhas no interior do caminho

O núcleo tem sete vértices e seis arestas, dadas por **p → g**, **y → g**, **p → c**, **a → c**, **b → c** e **c → z**. Prolongue o núcleo pelo caminho dirigido **g → u₁ → … → uᵣ → v**. Para **r = 0**, use a aresta **g → v**. Acrescente **h → w → v**, quatro folhas apontando para **h** e **t** folhas adicionais apontando para **v**. Todas as posições são distintas.

| Parâmetros | Vértices na árvore | Ordem suficiente do torneio |
|---|---:|---:|
| r = 3, t = 0 | 17 | 22 |
| r = 3, t = 1 | 18 | 23 |
| r = 3, t = 2 | 19 | 25 |
| r ≥ 0, t ≥ 1 | n = r + t + 14 | 2r + 2t + 15 = **2n − 13** |
| r ≥ 0, t = 0 | n = r + 14 | 2r + 16 = **2n − 12** |

Assim podemos variar ao mesmo tempo o comprimento do caminho e a quantidade de folhas que chegam ao vértice interior **v**. As demais orientações são as especificadas acima. [Contagem e cota da família](Sumner_LeafyBend.lean) · [Caso sem folhas adicionais](Sumner_LeafyExamples.lean)

## Por que 23 bastam no exemplo?

1. **Escolha do centro h.** Em ordem 23, o lema de graus do projeto fornece um vértice com quatro predecessores e oito sucessores. Reserve **h** e quatro predecessores como folhas. No torneio restante de pelo menos 18 vértices, marque oito sucessores de **h** como candidatos a **w**.
2. **Escolha da ramificação v.** O novo lema de contagem garante uma aresta **w → v** partindo de uma marca e chegando a um vértice com pelo menos nove predecessores no torneio restante. Um é **w**. Reserve outro para a folha nova. Os sete restantes são candidatos ao papel de **u₃**.
3. **Encaixe do núcleo.** Apague **w**, **v** e a nova folha. Sobram pelo menos 15 vértices. Neles o ramo de dez vértices admite uma cópia com **u₃** em alguma das sete marcas. A aplicação resultante preserva as 17 arestas da árvore completa. [Lema de graus no centro](../17/Sumner_TurnFamily.lean) · [Lema de contagem](Sumner_MarkedScore.lean) · [Encaixe](Sumner_LeafyBend.lean)

Para o ramo curto, a rodada 19 permitia usar **r + 4** marcas em ordem **2r + 11**. O novo limiar é **2r + 9**. O ganho vem da escolha dos dois predecessores de **g**. Podemos chamar de **p** aquele que recebe a aresta do outro, **y**. Nem **p** nem **y** ocupam um sucessor de **p**. Ao reservar os cinco sucessores necessários para encaixar o ramo em **c**, economizamos duas posições. A obstrução da rodada 19 continua provando que **r + 4** é a quantidade mínima de marcas. [Construção](Sumner_LeanRun.lean) · [Equivalência com o número mínimo de marcas](Sumner_LeafyExamples.lean)

## O lema reutilizável

Em qualquer torneio com pelo menos **2k** vértices, para **k ≥ 4**, de qualquer conjunto de **k − 1** marcas sai uma aresta para um vértice de grau de entrada pelo menos **k**. O vértice alcançado pode ser marcado.

Para provar o lema, suponha que nenhuma marca alcance tal vértice. Seja **B** o conjunto dos vértices de grau de entrada menor que **k**, com **b** elementos. No máximo uma marca está fora de **B**, pois entre duas marcas sempre há uma aresta. Todo vértice de fora aponta para cada marca que está em **B**. Contamos então as **b(b − 1)/2** arestas internas a **B** e, separadamente, as arestas que vêm do complemento e chegam às marcas em **B**. Juntas, ultrapassam a soma máxima dos graus de entrada em **B**, que é **b(k − 1)**. O código também oferece o teste aritmético para outros tamanhos do torneio e do conjunto de marcas, além da versão com todas as setas da ligação invertidas. [Contagem formal](Sumner_MarkedScore.lean) · [Aplicação a qualquer ramo enraizado](Sumner_LeafyBend.lean)

## Comparação e próximo caso

Aplicando o Lema 15 de Dross e Havet à árvore de 18 vértices invertida, com raiz **v**, obtemos **18 + 9 − 1 + 2 = 28**. São nove folhas, e a componente descendente **z → c → p** contribui dois. A cota de 23 melhora essa aplicação específica. A prioridade bibliográfica e a cota ótima permanecem indeterminadas. [Dross e Havet, Lema 15](https://arxiv.org/pdf/1812.05167) · [Contexto da rodada 20](../20/README.md)

**Próximo caso.** Acrescentar à árvore de 18 vértices uma folha com a seta saindo de **v**. Na árvore de 19 vértices resultante, **v** precisa simultaneamente de uma folha que chega e outra que sai. O alvo inicial é 25, já alcançado quando as duas folhas chegam. A dificuldade é garantir um sucessor livre de **v** durante a escolha do ramo interno.

## Reprodução

Com Lean 4.8.0, mathlib v4.8.0, Python 3 e C++17, execute a partir da raiz do repositório

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../21/recheck.sh
```

O roteiro recompila os fontes, trata avisos como erros, audita os axiomas de dez teoremas e refaz a checagem das declarações do projeto no núcleo do Lean. A busca independente confere o critério de graus nos **2.131.019 torneios rotulados de ordens 1 a 7**, testa **2.340 possíveis raízes** do ramo curto e verifica injetividade e arestas em **476** pares de árvore e torneio. São 130 torneios de ordem 23 para o exemplo de 18 e outros 130 de ordem 22 para o de 17. [Auditoria](Sumner_Audit21.lean) · [Rechecagem no núcleo](Sumner_Replay21.lean) · [Busca independente](check_leafy.cpp) · [Registro](verification.log)
