func main() => integer
begin
    var last: integer = 2;
    var count: integer = 0;
    for i = 0 to last do
        last = 0;
        count = count + i;
    end;
    return count + last;
end;
