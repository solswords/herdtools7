func main() => integer
begin
    let first = 2;
    let last = 1;
    var total: integer = 5;
    for i = first to last do
        total = (total * 10) + i;
    end;
    return total;
end;
