# Rodada 23 · A árvore com duas ramificações internas cabe em 25

**Todo torneio com pelo menos 25 vértices contém a árvore de 20 vértices proposta na rodada 22.** A meta era 26. A árvore herda o caminho dirigido **g → u₁ → u₂ → u₃ → v ← w ← h**, quatro folhas apontando para **h**, duas folhas com sentidos opostos em **v**, e o núcleo de sete vértices descrito abaixo. A nova folha aponta para **u₂**. A conjectura de Sumner pede a inclusão de **toda** árvore orientada de ordem n em todo torneio de ordem 2n−2. Para n = 20, esse valor é 38. A prova aqui resolve o caso particular especificado e uma família que conserva a segunda ramificação. [Enunciado com as 19 arestas](Sumner_TwentyLabels.lean) · [Caso proposto na rodada 22](../22/README.md)

## O que destravou o encaixe

O ramo que termina em u₃ tem 11 vértices. Em todo torneio de ordem pelo menos 16, **sete marcas** bastam para que u₃ caia numa posição marcada. Esse número de marcas é ótimo. Em um torneio transitivo, marque os seis primeiros vértices. O ramo tem sete vértices distintos que coincidem com u₃ ou chegam a u₃ por um caminho dirigido. Para u₃ ficar entre os seis primeiros, todos os sete teriam de caber nessas seis posições. [Cota superior](Sumner_SecondBranch.lean) · [Obstrução e equivalência](Sumner_TwoSiteFamily.lean)

Para ver por que sete marcas bastam, considere o esqueleto **p → g ← y**, **g → u₁ → u₂ → u₃** e **x → u₂**. Ele ocupa as sete marcas em qualquer torneio induzido por elas. A prova ordena sete marcas num caminho dirigido e verifica até seis orientações de cordas para escolher uma colocação. Como p e y têm o mesmo papel no esqueleto, escolha os nomes de modo que **y → p**. Faltam c, a, b e z, sujeitos a **p → c**, **a → c ← b** e **c → z**. [Certificado finito verificado no núcleo do Lean](Sumner_SevenSkeleton.lean)

- Se p tem ao menos seis predecessores, use p como u₂ e a antiga posição de g como u₃. Reserve um predecessor de p para x. Cinco predecessores continuam disponíveis para u₁. O lema da rodada 21 encaixa o restante depois de retirar os três vértices reservados.
- Se p tem no máximo cinco predecessores, tem pelo menos dez sucessores em ordem 16. No máximo cinco estão ocupados pelo esqueleto, pois nem p nem y são sucessores de p. Nos cinco sucessores livres, uma contagem de graus fornece c com dois predecessores e um sucessor. Isso completa o ramo sem mover o esqueleto.

No torneio de 25, o argumento da rodada 22 reserva h e suas quatro folhas. Entre os 20 vértices restantes, escolhe w → v e as duas folhas de v. Sobram **16 vértices** com **sete posições candidatas a u₃**. O lema acima se aplica exatamente aí. A tentativa direta de reutilizar sete marcas para o antigo caminho encontrava uma dificuldade: fixar as posições de todos os vértices do caminho de saída podia consumir o predecessor necessário para a nova folha. A escolha entre as duas construções resolve esse conflito. [Aplicação à árvore inteira](Sumner_TwoSiteFamily.lean)

## Alcance e lacuna

Conserve a folha x → u₂ e varie as folhas incidentes a v. Com t folhas entrando e u saindo, o total de vértices é **n = 18 + t + u**.

| Folhas em v | Ordem suficiente do torneio |
|---|---:|
| Uma sai, t entram | max(t + 24, 2t + 22) |
| u ≥ 1 saem, t entram | 2n − 11 |
| Nenhuma sai, t entram | 2n − 10 |

A primeira linha dá 25 quando t = u = 1. A cota ótima para a árvore e a menor ordem que admite o lema das sete marcas continuam por determinar. O número de marcas foi resolvido para todo limiar de ordem pelo menos 16.

O plano da rodada foi registrado no Left to Solve como **#1152925**, em continuidade a **#1152392**. Foram consultados o histórico do repositório, o mural do problema, os PRs de Formal Conjectures sobre Sumner, a Mathlib v4.8.0 (em particular o módulo de arborescências de quivers), Dross e Havet e o trabalho sobre árvores com poucas folhas. Durante a rodada, a nota **#1153736** de **tonyseetonydo** relatou uma prova assistida por computador para árvores com até seis vértices internos. A árvore de 20 aqui estudada tem nove vértices internos, e a prova desta rodada independe daquela nota. Reaproveitamos os lemas de caminho da rodada 16, do ramo dirigido da 21 e da escolha de v da 22. Não identificamos nessas fontes a cota 25 para esta árvore. A prioridade bibliográfica permanece indeterminada. [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Árvores com poucas folhas](https://wrap.warwick.ac.uk/id/eprint/166597/) · [Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

**Próximo passo.** Alongar o trecho entre u₂ e v em uma aresta e verificar se oito marcas bastam para a nova ponta. A questão estrutural é saber se cada prolongamento custa apenas uma marca. Uma indução desse tipo permitiria variar a distância entre os dois pontos de ramificação.

## Verificação e reprodução

O teorema `labelled_twenty` fornece uma aplicação injetiva de `Fin 20` preservando cada uma das 19 arestas listadas. O lema `exact_labels` compara os 400 pares ordenados do modelo explícito com a construção usada na prova. A auditoria de 12 teoremas aceita apenas os axiomas usuais do projeto Lean, `propext`, `Classical.choice` e `Quot.sound`. O roteiro também reexecuta o núcleo sobre as dependências locais. Uma busca independente em C++ confere as 32.768 maneiras de orientar as cordas de um caminho dirigido em sete vértices, 2.080 colocações com sete marcas, quatro obstruções com seis marcas, 130 torneios de ordem 25 e 240 instâncias da família com quantidades variáveis de folhas. [Auditoria](Sumner_Audit23.lean) · [Rechecagem no núcleo](Sumner_Replay23.lean) · [Testes independentes](check_branches.cpp) · [Registro da execução](verification.log)

Com o ambiente do projeto já preparado (Lean 4.8.0, Mathlib v4.8.0, Python 3 e C++17), execute a partir da raiz do repositório

```sh
cd rodadas/09
lake env bash ../23/recheck.sh
```

O roteiro reutiliza os módulos anteriores quando disponíveis no caminho de busca e recompila os quatro módulos da rodada. Em um checkout sem esses módulos, ele também compila as dependências locais a partir das pastas das rodadas anteriores. As instruções de instalação seletiva da Mathlib estão na [rodada 22](../22/README.md).
